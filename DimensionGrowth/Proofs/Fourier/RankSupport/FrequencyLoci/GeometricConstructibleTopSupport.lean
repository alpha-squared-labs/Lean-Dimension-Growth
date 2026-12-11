/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricConstructiblePhaseRank
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierSmoothTopAffineExt
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineSpaceBoundaryDimension
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistGeometricOpenRanks

/-! Top-degree detection on the fixed geometric rank. The cut is chosen
from the geometric domain before the marked charts. Its restriction to
each such chart is the full regular Artin–Schreier coefficient tower. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Module
namespace DimensionGrowth
open FourierConstructibleCurve EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {p n m b e : ℕ}
local notation "κ" => Alg k
variable (T : Twists k p n m) (size : T.size b) (z : Vec (Alg k) p) (w : Vec (Alg k) m)
local notation "S₀" => T.domain z
local notation "P₀" => T.phasePolynomial z w

def Twists.constructiblePhaseModel (pt : (S₀).Nonempty) :
    ConstructiblePhaseModel (k := k) (S₀) (fun x ↦ eval x (P₀)) where
  inhabitedDomain := pt
  locus := T.constructibleSchemeDomain size z
  constructible := T.constructibleSchemeDomain_isConstructible size z
  membership := affinePoint_mem_fourierSchemeDomain _ _
  phase := Ideal.Quotient.mk _ (P₀)
  evaluation_eq := fun _ _ ↦ rfl

theorem Twists.geometricRanks_curve (E : EtaleData) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (dim : affineDim (S₀) = 1) (unit : T.unit = 1) (i : ℕ) :
    (E.withGeometricRanks ι).rank T.family ψ (Fin.append z w) i =
      finrank Coeff (T.curveAdicCohomology size z w dim ι ψ i) := by
  have small : affineDim (T.family.domain (Fin.append z w)) ≤ 1 := by
    change affineDim (T.domain (front (Fin.append z w))) ≤ 1
    rw [show front (Fin.append z w) = z from funext (Fin.append_left z w)]
    exact dim.le
  rw [geometricRanks_low E ι _ ψ _ i small]
  exact T.geometricOpenRanks_curve size z w dim E ι ψ unit i

/-- The plane estimate uses just traces and Betti bounds on this realization. -/
theorem geometricRanks_parameterRanks (E : EtaleData) (ι : Coeff →+* ℂ) :
    PlanePhaseCover.ParameterRanks (E.withGeometricRanks ι) := by
  intro d
  obtain ⟨N,h⟩ := PlanePhaseCover.geometricOpenParameterRanks E ι d
  refine ⟨N,?_⟩
  intro k _ _ high P irr deg finite ψ nt i lo hi
  have small : affineDim ((PlanePhaseCover.phase P).domain 0) ≤ 1 :=
    (affineDim_mono (show PlanePhaseCover.locus (geometric P) ⊆ affinePlaneZeros (geometric P) from fun _ x ↦ x.1)).trans
      (affineDim_le_of_dimAtMost (hypersurface_dimAtMost (d := 1) irr.ne_zero))
  rw [geometricRanks_low E ι _ ψ 0 i small]
  exact h k high P irr deg finite ψ nt i lo hi

theorem Twists.geometricRanks_higher_eq (E : EtaleData) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (unit : T.unit = 1) (above : 1 < affineDim (S₀)) (odd : ringChar k ≠ 2) (pt : (S₀).Nonempty) (i : ℕ) :
    (E.withGeometricRanks ι).rank T.family ψ (Fin.append z w) i =
      finrank Coeff ((T.constructiblePhaseModel size z w pt).compactModule odd ι ψ i) := by
  have units (x) (_hx : x ∈ S₀) : (T.frozenPolynomialPhase z w).unit 0 x = 1 := by
    simp [Twists.frozenPolynomialPhase,unit,geometric]
  calc
    _ = (E.withGeometricRanks ι).rank (T.frozenPolynomialPhase z w) ψ 0 i :=
      (geometricRanks_fibre E ι k (p+m) n T.family ψ (Fin.append z w) i).trans
        (congrArg (fun B : Phase k 0 n ↦ (E.withGeometricRanks ι).rank B ψ 0 i)
          (T.family_geometricFibre_eq_frozen z w))
    _ = finrank Coeff ((T.constructiblePhaseModel size z w pt).compactModule odd ι ψ i) :=
      geometricRanks_constructible E ι (T.frozenPolynomialPhase z w) ψ 0 i odd above units (T.constructiblePhaseModel size z w pt)

include size in
/-- At dimension at least two, compute the leading rank on its defining
compactification for every marked system of phase charts. -/
theorem Twists.geometricRanks_higherTop (E : EtaleData) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (nt : ψ ≠ 1) (unit : T.unit = 1) (dim : affineDim (S₀) = ↑(e+2))
    (high : fourierConstructibleTopCutoff b < ringChar k) (off : w ∉ T.levelExceptions (e+2) z)
    (bound : FourierFiniteTypeDimensionBound (κ) (e+1)) (degree : FourierStacksExtTopDegree (κ) (e+2)) :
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
  calc
    _ = finrank Coeff (Z.compactModule odd ι ψ (2*(e+2))) :=
      T.geometricRanks_higher_eq size z w E ι ψ unit above odd pt _
    _ = 0 := by
      let := fourierAmbientRing_nontrivial (e := e+1) dim
      let : NeZero (2 : κ) := ⟨by simpa only [map_ofNat] using
        (map_ne_zero (algebraMap k (κ))).mpr (Ring.two_ne_zero odd)⟩
      let M := fourierAmbientCoverModel (k := k) (K := κ) (Ideal.Quotient.mk (vanishingIdeal (κ) (S₀)) (P₀))
      have top := fourierAmbientCutCompact_phaseTop (e := e+1) dim M A.y A.t A.g A.charts
        (fun C ↦ (A.charts C).ambientCohomology dim C.property M odd) Z.cut (by
          intro a C
          let j := fourierChartInClosure dim C (A.y C) (A.g C)
          have : IsOpenImmersion j := ((A.charts C).ambientPrincipal dim C.property).choose_spec.choose_spec.2.2.1
          exact Z.cut_restriction j ((A.charts C).range_subset_schemeDomain dim C (T.baseFibre_complexity size z))
            ((fourierAmbientIntegralLevels (e := e+1) dim (P₀)).obj ⟨a⟩)) large bound degree
      have zero : IsZero (Z.compactModule odd ι ψ (2*(e+2))) := top.2 ι ψ nt
      have := ModuleCat.isZero_iff_subsingleton.mp zero
      exact finrank_zero_of_subsingleton

/-- Pass from the off-exception highest rank on fibres of dimension two
or more to the top-component assertion in every dimension. -/
theorem geometricRanks_topPhaseComponents_of_higherTop (E : EtaleData) (ι : Coeff →+* ℂ)
    (higher : ∀ (k : Type) [Field k] [Fintype k] (p n m b e : ℕ) (T : Twists k p n m)
      (_ : T.size b) (z : Vec (Alg k) p) (w : Vec (Alg k) m) (ψ : AddChar k ℂ),
      ψ ≠ 1 → T.unit = 1 → affineDim (T.domain z) = ↑(e+2) → fourierConstructibleTopCutoff b < ringChar k →
      w ∉ T.levelExceptions (e+2) z → (E.withGeometricRanks ι).rank T.family ψ (Fin.append z w) (2*(e+2)) = 0) :
    TopPhaseComponentInput (E.withGeometricRanks ι) false := by
  intro b
  obtain ⟨N,curves⟩ := fourier_uniformOriginalCurveAdic b
  refine ⟨max N (fourierConstructibleTopCutoff b),?_⟩
  intro k _ _ large p n m T ψ nt size unit _ z e dim w hw
  have high := (le_max_right ..).trans_lt large
  cases e with
  | zero =>
    have pt : (T.domain z).Nonempty := by
      by_contra! empty
      rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at dim
      exact WithBot.bot_ne_coe dim
    obtain ⟨x,hx⟩ := pt
    exact ⟨{x},point_topComponent hx,fun u hu v hv ↦ by
      rw [Set.mem_singleton_iff] at hu hv
      rw [hu,hv]⟩
  | succ e =>
    apply (T.levelExceptions_iff z w dim (Nat.succ_pos e)).mp
    by_contra off
    apply hw
    cases e with
    | zero =>
      rw [T.geometricRanks_curve size z w E ι ψ dim (unit rfl)]
      have := ModuleCat.isZero_iff_subsingleton.mp
        (curves k ((le_max_left ..).trans_lt large) p n m T size z w dim off ι ψ nt 0)
      exact finrank_zero_of_subsingleton
    | succ e => exact higher k p n m b e T size z w ψ nt (unit rfl) dim high off

theorem geometricRanks_topPhaseComponents (E : EtaleData) (ι : Coeff →+* ℂ)
    (bound : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ e, FourierFiniteTypeDimensionBound (Alg k) (e+1))
    (degree : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ e, FourierStacksExtTopDegree (Alg k) (e+2)) :
    TopPhaseComponentInput (E.withGeometricRanks ι) false :=
  geometricRanks_topPhaseComponents_of_higherTop E ι fun k _ _ _ _ _ _ e T size z w ψ nt unit dim high off ↦
    let odd := ne_of_gt ((le_max_left 2 _).trans_lt high)
    T.geometricRanks_higherTop size z w E ι ψ nt unit dim high off (bound k odd e) (degree k odd e)

open scoped EtaleCompactSections.BoundaryCoefficients in
theorem geometricRanks_fourierSupport (E : EtaleData) (ι : Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι))
    (spaces : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ i, 0 < i →
      (Spec (.of (MvPolynomial (Fin i) (Alg k)))).etaleCohomologicalDimension ≤ i)
    (top : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ e, FourierStacksExtTopDegree (Alg k) (e+2)) :
    Claim.fourierSupport (E.withGeometricRanks ι) :=
  fourierSupport_of_topPhaseComponents _ false fourier (geometricRanks_topPhaseComponents E ι
    (fun k _ _ odd _ ↦ fourierFiniteTypeDimensionBound_of_affineSpace _ (fun i pos _ ↦ spaces k odd i pos)) top)

open scoped EtaleCompactSections.BoundaryCoefficients in
theorem geometricRanks_fourierSupport_of_finiteEtaleCharts (E : EtaleData) (ι : Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι))
    (spaces : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ i, 0 < i →
      (Spec (.of (MvPolynomial (Fin i) (Alg k)))).etaleCohomologicalDimension ≤ i)
    (top : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ e,
      FourierFiniteEtaleAffineTopDegree (Alg k) (e+2)) : Claim.fourierSupport (E.withGeometricRanks ι) :=
  geometricRanks_fourierSupport E ι fourier spaces (fun k _ _ odd e ↦
    fourierStacksExtTopDegree_of_finiteEtaleAffine (e+1)
      (fourierFiniteTypeDimensionBound_of_affineSpace _ (fun i pos _ ↦ spaces k odd i pos)) (top k odd e))

end DimensionGrowth
