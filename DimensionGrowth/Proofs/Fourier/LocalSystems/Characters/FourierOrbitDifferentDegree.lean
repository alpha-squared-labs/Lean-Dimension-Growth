/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierOrbitWildDifferent
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierOrbitWildDifferent
import all DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupWildDifferent
import TauCeti.RingTheory.Valuation.RamificationGroup
import TauCeti.RingTheory.Valuation.Surjective
import TauCeti.Algebra.GroupWithZero.Range

/-! At a geometric puncture the ramification index of a fixed valuation
ring is the size of its sheet orbit. We can therefore write its Swan
contribution using just the trace-different multiplicities and orbit counts. -/
public noncomputable section
open IsLocalRing TauCeti.IsLocalRing
open scoped WithZero ENNReal Classical IntermediateField
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity FixedSquareEllipticOpen
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F N : Type} [Field F] [Field N] [Algebra F N] [FiniteDimensional F N]
    (w : Valuation N ℤᵐ⁰) (nw : Function.Surjective w)
local notation "O" => w.valuationSubring
local notation "D₀" => (O).decompositionSubgroup F
local notation "Fix" H:arg => FixedPoints.subalgebra ℤ (↥(O)) H
variable [closed : IsAlgClosed (ResidueField (w.valuationSubring.comap (algebraMap F N)))]

/-- The arithmetic coefficient of the trace different, before subtracting
the tame correction. Both rings are the actual local invariant rings. -/
def subgroupDifferentMultiplicity (H : Subgroup (D₀)) : ℕ :=
  have : Nontrivial w.valueGroup := w.nontrivial_valueGroup_of_surjective nw
  have : IsDiscreteValuationRing (O) := w.valuationSubring_isDiscreteValuationRing
  let := TauCeti.fixedPointsSubalgebraAlgebra ℤ (↥(O)) H
  have := TauCeti.faithfulSMul_fixedPoints_subalgebra ℤ (↥(O)) H
  have : Module.IsTorsionFree (Fix (D₀)) (Fix H) := FaithfulSMul.to_isTorsionFree _ _
  multiplicity (maximalIdeal (Fix H)) (differentIdeal (Fix (D₀)) (Fix H))

include closed nw in
/-- The intermediate ramification index equals the index in the decomposition group,
including for subgroups which are not normal. -/
theorem geometricFixedRamificationIdx (H : Subgroup (D₀)) :
    letI := TauCeti.fixedPointsSubalgebraAlgebra ℤ (↥(O)) H
    (maximalIdeal (Fix H)).ramificationIdx (Fix (D₀)) = H.index := by
  have : Nontrivial w.valueGroup := w.nontrivial_valueGroup_of_surjective nw
  have : IsDiscreteValuationRing (O) := w.valuationSubring_isDiscreteValuationRing
  let := TauCeti.fixedPointsSubalgebraAlgebra ℤ (↥(O)) H
  have := TauCeti.faithfulSMul_fixedPoints_subalgebra ℤ (↥(O)) H
  have := TauCeti.isScalarTower_fixedPoints_subalgebra ℤ (↥(O)) H
  have := TauCeti.FixedPoints.moduleFinite_subalgebra_of_isDiscreteValuationRing ℤ (↥(O)) H
  have : SMulCommClass H (Fix H) (O) := ⟨fun g b a ↦ by
    change g • (b.val*a) = b.val*(g • a)
    rw [smul_mul',show g • b.val = b.val from b.property g]⟩
  have : SMulCommClass (D₀) (Fix (D₀)) (O) := ⟨fun g b a ↦ by
    change g • (b.val*a) = b.val*(g • a)
    rw [smul_mul',show g • b.val = b.val from b.property g]⟩
  have sub := zero_eq_e (↥(Fix H)) (↥(O)) H (subgroupFixedResidue_surjective w H)
  rw [←subgroupOf_ramificationGroup (D₀) (O) H,ramificationGroup_zero_eq_inertiaSubgroup,
    inertia_eq_top_of_closed_residue,Subgroup.top_subgroupOf,Subgroup.card_top] at sub
  have onto : Function.Surjective (ResidueField.map (algebraMap (Fix (D₀)) (O))) := by
    let b := placeInclusion (F := F) (O)
    have surf := (IsAlgClosed.ringHom_bijective_of_isIntegral _ (placeResidueMap_isIntegral (F := F) (O))).surjective
    intro z
    obtain ⟨t,ht⟩ := surf z
    obtain ⟨u,rfl⟩ := residue_surjective t
    exact ⟨residue _ (⟨b u, fun g ↦ Subtype.ext (g.val.commutes (u : F))⟩ : Fix (D₀)),ht⟩
  have all := zero_eq_e (↥(Fix (D₀))) (↥(O)) (D₀) onto
  rw [ramificationGroup_zero_eq_inertiaSubgroup,inertia_eq_top_of_closed_residue,Subgroup.card_top] at all
  have tower := Ideal.ramificationIdx_tower (R := ↥(Fix (D₀))) (q := maximalIdeal (Fix H)) (r := maximalIdeal (O))
  rw [← all,← sub] at tower
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (tower.symm.trans H.index_mul_card.symm)

include closed in
theorem subgroupWildDifferent_eq_multiplicity (H : Subgroup (D₀)) :
    subgroupWildDifferent w nw H = (subgroupDifferentMultiplicity w nw H : ℤ) + 1 - H.index := by
  have : Nontrivial w.valueGroup := w.nontrivial_valueGroup_of_surjective nw
  have : IsDiscreteValuationRing (O) := w.valuationSubring_isDiscreteValuationRing
  let := TauCeti.fixedPointsSubalgebraAlgebra ℤ (↥(O)) H
  change _ + 1 - ((maximalIdeal (Fix H)).ramificationIdx (Fix (D₀)) : ℤ) = _
  rw [geometricFixedRamificationIdx w nw H]
  rfl

/-- Summing orbit sizes via stabilizer indices recovers all the sheets. -/
theorem sum_orbitStabilizer_indices (G X : Type) [Group G] [MulAction G X] [Fintype X]
    [Fintype (Quotient (MulAction.orbitRel G X))] :
    ∑ t : Quotient (MulAction.orbitRel G X), (MulAction.stabilizer G t.out).index = Nat.card X := by
  classical
  let U := Quotient (MulAction.orbitRel G X)
  let (a : U) : Fintype (MulAction.orbit G a.out) := Fintype.ofFinite _
  have equiv := MulAction.selfEquivSigmaOrbits G X
  rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro t _
  rw [MulAction.index_stabilizer, ←Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

include closed in
/-- At a geometric place the only noncombinatorial part of permutation Swan
is the sum of the actual arithmetic different exponents. -/
theorem quotientPermutationSwan_eq_differentDegree (S X : Type) [Field S] [MulAction (Gal(N/F)) X]
    [Fintype X] [Fintype (Quotient (MulAction.orbitRel (D₀) X))] :
    (quotientUpperSwan F w (sheetPermutationAction S (Gal(N/F)) X)).toReal =
      (∑ t : Quotient (MulAction.orbitRel (D₀) X), (subgroupDifferentMultiplicity w nw
        (MulAction.stabilizer (D₀) t.out) : ℝ)) + Nat.card (Quotient (MulAction.orbitRel (D₀) X)) - Nat.card X := by
  rw [quotientPermutationSwan_eq_orbitDifferents w nw S X]
  simp only [subgroupWildDifferent_eq_multiplicity,Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_one,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    ←Nat.cast_sum,sum_orbitStabilizer_indices,Nat.card_eq_fintype_card]

end DimensionGrowth.Fourier
