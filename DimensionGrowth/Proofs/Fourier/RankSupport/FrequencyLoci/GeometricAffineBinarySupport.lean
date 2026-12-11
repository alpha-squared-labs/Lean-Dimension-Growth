/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricConstructibleTopSupport
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineSpaceBinaryFibre
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSurfaceModTwoTrace
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteEtaleBinaryCard

/-! The `Claim.fourierSupport` untwisted support conclusion on the fixed geometric realization
from exponent-two affine-space vanishing and the smooth binary chart bound. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Module
namespace DimensionGrowth
open FourierConstructibleCurve EtaleCompactSections EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {p n m b e : ℕ}
local notation "κ" => Alg k
variable (T : Twists k p n m) (size : T.size b) (z : Vec (Alg k) p) (w : Vec (Alg k) m)
local notation "S₀" => T.domain z
local notation "P₀" => T.phasePolynomial z w

include size in
theorem Twists.geometricRanks_higherTop_of_affineBinaryBound (E : EtaleData) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (nt : ψ ≠ 1) (unit : T.unit = 1) (dim : affineDim (S₀) = ↑(e+2))
    (high : fourierConstructibleTopCutoff b < ringChar k) (off : w ∉ T.levelExceptions (e+2) z)
    (bound : 0 < e → FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin (e+1)) (κ)))) 2 (e+1)) (trace : FourierFiniteEtaleAffineTrace (κ) (e+2) 2 False) :
    (E.withGeometricRanks ι).rank T.family ψ (Fin.append z w) (2*(e+2)) = 0 := by
  let A := fourierChosenConstructibleTop (e := e+1) T size z w dim high off
  have large := (Twists.fourierTopComponentThreshold b).choose_spec k
    (((le_max_right _ _).trans (le_max_right _ _)).trans_lt high) p n m T size z (e+2) dim
  have odd : ringChar k ≠ 2 := ne_of_gt ((le_max_left 2 _).trans_lt high)
  have pt : (S₀).Nonempty := by
    by_contra! empty
    rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at dim
    exact WithBot.bot_ne_coe dim
  let Z := T.constructiblePhaseModel size z w pt
  have above : 1 < affineDim (S₀) := by rw [dim]; exact_mod_cast (show 1 < e+2 by omega)
  rw [T.geometricRanks_higher_eq size z w E ι ψ unit above odd pt _]
  let := fourierAmbientRing_nontrivial (e := e+1) dim
  let : NeZero (2 : κ) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (κ))).mpr (Ring.two_ne_zero odd)⟩
  let M := fourierAmbientCoverModel (k := k) (K := κ) (Ideal.Quotient.mk (vanishingIdeal (κ) (S₀)) (P₀))
  let v C := fourierChartInClosure dim C (A.y C) (A.g C)
  have : ∀ C, IsOpenImmersion (v C) := fun C ↦ ((A.charts C).ambientPrincipal dim C.property).choose_spec.choose_spec.2.2.1
  let o := Sigma.desc v
  have : IsOpenImmersion o := isOpenImmersion_sigmaDesc _ v (fourierChartInClosure_disjoint dim A.y A.t A.g A.charts)
  have inside : Set.range o ⊆ Z.locus := by
    rintro _ ⟨x,rfl⟩
    let U := fun C ↦ (Arrow.mk (v C)).left
    obtain ⟨C,u,eq⟩ := (sigmaOpenCover U).exists_eq x
    change Sigma.ι U C u = x at eq
    rw [← eq]
    have e' := congrArg (fun (f : U C ⟶ _) ↦ f u) (Sigma.ι_comp_desc v C)
    exact (A.charts C).range_subset_schemeDomain dim C (T.baseFibre_complexity size z) ⟨u,e'.symm⟩
  have agrees (a : ℕ) := Z.cut_restriction o inside ((fourierAmbientIntegralLevels (e := e+1) dim (P₀)).obj ⟨a⟩)
  have zero : IsZero (Z.compactModule odd ι ψ (2*(e+2))) := by
    cases e with
    | zero =>
      exact fourierSurfaceCutCompact_specialize_of_modTwoTrace dim M A.y A.t A.g A.charts Z.cut Z.cut_finite
        agrees large odd trace ι ψ nt
    | succ e =>
      exact fourierAmbientCutCompact_specializeOfAffineBinaryBound (e := e+2) dim M A.y A.t A.g A.charts Z.cut
        agrees large odd (bound (Nat.succ_pos _)) trace ι ψ nt
  have := ModuleCat.isZero_iff_subsingleton.mp zero
  exact finrank_zero_of_subsingleton

open scoped EtaleCompactSections.BoundaryCoefficients in
theorem geometricRanks_fourierSupport_of_affineBinaryTrace (E : EtaleData) (ι : Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι))
    (spaces : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ e : ℕ,
      FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin (e+2)) (Alg k)))) 2 (e+2))
    (top : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ e,
      FourierFiniteEtaleAffineTrace (Alg k) (e+2) 2 False) : Claim.fourierSupport (E.withGeometricRanks ι) := by
  apply fourierSupport_of_topPhaseComponents _ false fourier
  apply geometricRanks_topPhaseComponents_of_higherTop E ι
  intro k _ _ p n m b e T size z w ψ nt unit dim high off
  have odd := ne_of_gt ((le_max_left 2 _).trans_lt high)
  apply T.geometricRanks_higherTop_of_affineBinaryBound size z w E ι ψ nt unit dim high off _ (top k odd e)
  intro pos
  cases e with
  | zero => omega
  | succ e => exact spaces k odd e

open scoped EtaleCompactSections.BoundaryCoefficients in
/-- Untwisted support on the original frequency space. Outside the Fourier
input one needs only standard affine spaces of dimension at least two
and an order bound on constant mod-two cohomology of the integral charts. -/
theorem geometricRanks_fourierSupport_of_affineBinaryBound (E : EtaleData) (ι : Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι))
    (spaces : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ e : ℕ,
      FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin (e+2)) (Alg k)))) 2 (e+2))
    (top : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ e,
      FourierFiniteEtaleAffineBinaryBound (Alg k) (e+2)) : Claim.fourierSupport (E.withGeometricRanks ι) :=
  geometricRanks_fourierSupport_of_affineBinaryTrace E ι fourier spaces
    (fun k _ _ odd e ↦ (fourierFiniteEtaleAffineTrace_iff_binaryBound (e+2)).mpr (top k odd e))

end DimensionGrowth
