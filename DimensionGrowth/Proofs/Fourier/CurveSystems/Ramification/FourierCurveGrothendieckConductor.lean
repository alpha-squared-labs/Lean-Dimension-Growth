/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveGrothendieckSwan
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCommonPermutationDifferent
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveConductor

/-! On the common finite quotient, the defect of the original compact Euler
formula defines an additive invariant in the residual coefficient field. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Module TauCeti
open scoped WithZero MonoidAlgebra Classical
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity FixedSquareEllipticOpen
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {S G : Type} [Field S] [Group G] [Finite G]

/-- The exact class of a finite representation on its original vector space. -/
@[expose] def residualClass (A : FDRep S G) : ExactK0 (finiteModulesExactStructure S[G]) :=
  letI := Module.Finite.of_restrictScalars_finite S S[G] (Representation.asModule A.ρ)
  ExactK0.of (FGModuleCat.of S[G] (Representation.asModule A.ρ))

/-- Rank on the exact group of residual representations. -/
def residualRankK0 : ExactK0 (finiteModulesExactStructure S[G]) →+ ℤ :=
  liftFDRepK0 (fun A : FDRep S G ↦ (finrank S A : ℤ)) fun _ h ↦ by
    obtain ⟨f,g,_,_,hi,he,hs⟩ := residualSequence_maps h
    exact_mod_cast rank_exact f g hi he hs

theorem residualRankK0_of (A : FDRep S G) :
    residualRankK0 (residualClass A) = (finrank S A : ℤ) := by
  unfold residualRankK0 residualClass
  apply liftFDRepK0_of

attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
    (C : CommonConductorCover Q)
local notation "F₀" => RatFunc (Alg k)
local notation "κ" => IsLocalRing.ResidueField Q.R
local notation "Γ" => Gal(C.N/(F₀))
local notation "res" => (AlgEquiv.restrictNormalHom (F := F₀) (K₁ := GenericPoint (Alg k)) C.N)

variable (odd : ringChar k ≠ 2)

private theorem restrictionKerOpen :
    IsOpen ((res).ker : Set (GeometricGroup (Alg k))) :=
  (isOpen_discrete ({1} : Set (Γ))).preimage (InfiniteGalois.restrictNormalHom_continuous C.N.toIntermediateField)

private theorem levelChar : CharP C.N (ringChar k) :=
  charP_of_injective_algebraMap (algebraMap k C.N).injective _

omit [Fintype k] in
include odd in
private theorem geometricTwo : NeZero (2 : Alg k) := by
  constructor
  simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)

/-- For a finite level unramified on the original open, the invariant with binary coefficients
measures the Euler formula with the original labelled punctures. -/
def CommonConductorCover.eulerDefectOver (S : Type) [Field S] [Finite S] [CharP S 2]
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker) (odd : ringChar k ≠ 2) :
    ExactK0 (finiteModulesExactStructure (MonoidAlgebra S (Γ))) →+ ℝ := by
  letI := geometricTwo odd
  letI := levelChar C
  letI : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  exact (Int.castAddHom ℝ).comp (quotientCompactEulerK0 D.u (res) descends (restrictionKerOpen C)) -
    ((2 - P.card : ℤ) • ((Int.castAddHom ℝ).comp residualRankK0)) +
    ∑ x : P, quotientSwanK0 odd (C.w x) (C.normalized x)

/-- Evaluation of the additive invariant on any geometric realization of a finite
representation, using the labelled valuations of the original curve. -/
theorem CommonConductorCover.eulerDefectOver_apply (S : Type) [Field S] [Finite S] [CharP S 2]
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker) (odd : ringChar k ≠ 2)
    (A : FDRep S (Γ))
    (L : GenericCurveLocalSystem (Alg k) D.u (A.ρ.comp (res))) :
    C.eulerDefectOver D S descends odd (residualClass A) =
      (L.compactEuler : ℝ) - (2 - P.card : ℝ) * finrank S A +
        ∑ x : P, (coefficientSwan (Q.O x) (A.ρ.comp (res))).toReal := by
  let := geometricTwo odd
  let := levelChar C
  let : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  have localSwan (x : P) : coefficientSwan (Q.O x) (A.ρ.comp (res)) = quotientUpperSwan (F₀) (C.w x) A.ρ := by
    have := coordinatePlaceResidue_closed x.val
    exact coefficientSwan_eq_of_finiteHerbrand (Q.O x) C.N (C.w x) (C.above x)
      (fun t _ {_ _} le ↦ finiteRestriction_map_upper _ (parameterPlace x.val)
        (parameterPlace_surjective x.val) (D.above x) t le)
      (A.ρ.comp (res)) A.ρ (Representation.Equiv.refl _)
  have es := quotientCompactEulerK0_of D.u (res) descends (restrictionKerOpen C) A L
  have sw x := quotientSwanK0_of odd (C.w x) (C.normalized x) A
  change quotientCompactEulerK0 D.u (res) descends (restrictionKerOpen C) (residualClass A) = _ at es
  unfold CommonConductorCover.eulerDefectOver
  simp only [AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, AddMonoidHom.zsmul_apply,
    AddMonoidHom.finsetSum_apply, es, residualRankK0_of, Int.coe_castAddHom, zsmul_eq_mul, Int.cast_sub, Int.cast_ofNat,
    Int.cast_natCast]
  simp_rw [localSwan, show ∀ x : P, quotientSwanK0 odd (C.w x) (C.normalized x) (residualClass A) = _ from sw]

/-- Zero defect on a class is the actual Euler–Poincaré equality for
every sheaf on the original open realizing that class. -/
theorem CommonConductorCover.eulerDefectOver_eq_zero_iff (S : Type) [Field S] [Finite S] [CharP S 2]
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker) (odd : ringChar k ≠ 2)
    (A : FDRep S (Γ))
    (L : GenericCurveLocalSystem (Alg k) D.u (A.ρ.comp (res))) :
    letI := Fintype.ofEquiv P D.boundary
    C.eulerDefectOver D S descends odd (residualClass A) = 0 ↔ L.eulerPoincare (Q.O ∘ D.boundary.symm) := by
  let := Fintype.ofEquiv P D.boundary
  have bd : Nat.card (punctures (Alg k) D.u) = P.card := (Nat.card_congr D.boundary.symm).trans (by simp)
  rw [C.eulerDefectOver_apply D S descends odd A L]
  unfold GenericCurveLocalSystem.eulerPoincare
  rw [bd, ← Equiv.sum_comp D.boundary (fun x ↦ (coefficientSwan ((Q.O ∘ D.boundary.symm) x) (A.ρ.comp (res))).toReal)]
  simp only [Function.comp_apply, D.boundary.symm_apply_apply]
  constructor <;> intro h <;> linarith

/-- For a finite level unramified on the original open, this invariant
measures the Euler formula with the original labelled punctures. -/
def CommonConductorCover.eulerDefect
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker) (odd : ringChar k ≠ 2) :
    ExactK0 (finiteModulesExactStructure (MonoidAlgebra (κ) (Γ))) →+ ℝ :=
  C.eulerDefectOver D (κ) descends odd

/-- Zero defect on a class is the actual Euler–Poincaré equality for
every sheaf on the original open realizing that class. -/
theorem CommonConductorCover.eulerDefect_eq_zero_iff
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker) (odd : ringChar k ≠ 2)
    (A : FDRep (κ) (Γ))
    (L : GenericCurveLocalSystem (Alg k) D.u (A.ρ.comp (res))) :
    letI := Fintype.ofEquiv P D.boundary
    C.eulerDefect D descends odd (residualClass A) = 0 ↔ L.eulerPoincare (Q.O ∘ D.boundary.symm) :=
  C.eulerDefectOver_eq_zero_iff D (κ) descends odd A L
end DimensionGrowth.Fourier
