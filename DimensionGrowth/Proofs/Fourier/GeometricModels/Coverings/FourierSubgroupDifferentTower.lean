/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupHilbertDifferent
public import TauCeti.RingTheory.DedekindDomain.Different.Tower
public import TauCeti.RingTheory.DiscreteValuationRing.Inertia
import TauCeti.RingTheory.LocalRing.FixedPoints.Basic
import TauCeti.RingTheory.IsGaloisGroup.IntegralClosure
import TauCeti.RingTheory.Valuation.RamificationGroup

/-! For the original common local valuation the different of a nonnormal
subgroup quotient is the difference of the two Hilbert sums in the same
decomposition group, with the ramification index clearing the denominator. -/
public noncomputable section
open IsLocalRing IsDedekindDomain
open scoped Classical WithZero
namespace DimensionGrowth.Fourier
open TauCeti.IsLocalRing
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
variable {F N : Type} [Field F] [Field N] [Algebra F N] [FiniteDimensional F N]
    (w : Valuation N ℤᵐ⁰) [IsDiscreteValuationRing (↥w.valuationSubring)]
    [closed : IsAlgClosed (IsLocalRing.ResidueField (w.valuationSubring.comap (algebraMap F N)))]
local notation "O" => w.valuationSubring
local notation "D₀" => (O).decompositionSubgroup F
local notation "Fix" G:arg => FixedPoints.subalgebra ℤ (↥(O)) G

private theorem separableFractions (A B G : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [FaithfulSMul A B] [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] : Algebra.IsSeparable (FractionRing A) (FractionRing B) := by
  let := IsFractionRing.mulSemiringAction G B (FractionRing B)
  have := IsGaloisGroup.isGalois G (FractionRing A) (FractionRing B)
  infer_instance

include closed in
private theorem fullLocalDifferent :
    differentIdeal (Fix (D₀)) (O) = maximalIdeal (O) ^
      (∑ᶠ i : ℕ, (Nat.card (ramificationGroup (D₀) (O) (i:ℤ)) - 1)) := by
  let b := placeInclusion (F := F) (O)
  have onto := (IsAlgClosed.ringHom_bijective_of_isIntegral _
    (placeResidueMap_isIntegral (F := F) (O))).surjective
  have : Algebra.IsSeparable (ResidueField (Fix (D₀))) (ResidueField (O)) :=
    ⟨fun z ↦ by
      obtain ⟨t,ht⟩ := onto z
      obtain ⟨u,rfl⟩ := residue_surjective t
      let a : Fix (D₀) := ⟨b u, fun g ↦ Subtype.ext (g.val.commutes (u : F))⟩
      have eq : algebraMap (ResidueField (Fix (D₀))) (ResidueField (O))
        (residue (Fix (D₀)) a) = z := ht
      exact eq ▸ isSeparable_algebraMap (residue (Fix (D₀)) a)⟩
  have : SMulCommClass (D₀) (Fix (D₀)) (O) := ⟨fun g b a ↦ by
    change g • (b.val*a) = b.val*(g • a)
    rw [smul_mul',show g • b.val = b.val from b.property g]⟩
  exact TauCeti.differentIdeal_eq_pow_maximalIdeal_of_separable_residue (Fix (D₀)) (O) (D₀)

include closed in
/-- The coefficient of the subgroup quotient's different, multiplied by the
index in the upper valuation ring, is given by the common Hilbert filtration. -/
theorem subgroupQuotientDifferent_tower (H : Subgroup (D₀)) :
    let := TauCeti.fixedPointsSubalgebraAlgebra ℤ (↥(O)) H
    letI := TauCeti.faithfulSMul_fixedPoints_subalgebra ℤ (↥(O)) H
    letI : Module.IsTorsionFree (Fix (D₀)) (Fix H) := FaithfulSMul.to_isTorsionFree _ _
    (maximalIdeal (O)).ramificationIdx (Fix H) *
        multiplicity (maximalIdeal (Fix H)) (differentIdeal (Fix (D₀)) (Fix H)) +
      (∑ᶠ i : ℕ, (Nat.card ((ramificationGroup (D₀) (O) (i:ℤ)).subgroupOf H) - 1)) =
      ∑ᶠ i : ℕ, (Nat.card (ramificationGroup (D₀) (O) (i:ℤ)) - 1) := by
  let := TauCeti.fixedPointsSubalgebraAlgebra ℤ (↥(O)) H
  have := TauCeti.faithfulSMul_fixedPoints_subalgebra ℤ (↥(O)) H
  have := TauCeti.isScalarTower_fixedPoints_subalgebra ℤ (↥(O)) H
  have := TauCeti.FixedPoints.moduleFinite_subalgebra_of_le ℤ (↥(O)) H
  have := TauCeti.FixedPoints.moduleFinite_subalgebra_of_isDiscreteValuationRing ℤ (↥(O)) H

  have := TauCeti.FixedPoints.isGaloisGroup_subalgebra ℤ (↥(O)) (D₀)
  have := separableFractions (↥(Fix (D₀))) (↥(O)) (D₀)
  let u := IsDiscreteValuationRing.maximalIdeal (Fix H)
  let v := IsDiscreteValuationRing.maximalIdeal (↥(O))
  have ht := TauCeti.multiplicity_differentIdeal_tower (A := ↥(Fix (D₀))) u v
  rw [fullLocalDifferent w,subgroupFixedDifferent_eq_hilbert w H] at ht
  have prime : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
  rw [show maximalIdeal (O) = v.asIdeal from rfl] at ht
  rw [multiplicity_pow_self_of_prime prime,multiplicity_pow_self_of_prime prime] at ht
  exact (Nat.add_comm _ _).trans ht.symm

end DimensionGrowth.Fourier
