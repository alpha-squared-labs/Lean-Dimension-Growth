/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupDifferentTower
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

private theorem truncateHilbert (f : ℕ → ℕ) (m : ℕ) (tail : ∀ i, m+1 ≤ i → f i = 0) :
    (∑ᶠ i, f i) = f 0 + ∑ i ∈ Finset.range m, f (i+1) := by
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (m+1)),Finset.sum_range_succ',Nat.add_comm]
  intro i hi
  by_contra hn
  exact hi (tail i (by simpa using hn))

private theorem zero_eq_e (A B G : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    [FaithfulSMul G B] (onto : Function.Surjective (ResidueField.map (algebraMap A B))) :
    Nat.card (ramificationGroup G B 0) = (maximalIdeal B).ramificationIdx A := by
  have : Algebra.IsSeparable (ResidueField A) (ResidueField B) := ⟨fun t ↦ by
    obtain ⟨u,rfl⟩ := onto t
    exact isSeparable_algebraMap u⟩
  exact natCard_ramificationGroup_zero

include closed in
/-- Removing the tame term from the actual subgroup-quotient different leaves
exactly the cardinality defects in the positive lower groups. The cutoff can be
chosen once for every subgroup at this place. -/
theorem subgroupQuotientWildDifferent (m : ℕ) (stop : ∀ i : ℕ, m+1 ≤ i →
    ramificationGroup (D₀) (O) (i:ℤ) = ⊥) (H : Subgroup (D₀)) :
    let := TauCeti.fixedPointsSubalgebraAlgebra ℤ (↥(O)) H
    letI := TauCeti.faithfulSMul_fixedPoints_subalgebra ℤ (↥(O)) H
    letI : Module.IsTorsionFree (Fix (D₀)) (Fix H) := FaithfulSMul.to_isTorsionFree _ _
    ((maximalIdeal (O)).ramificationIdx (Fix H) : ℤ) *
      ((multiplicity (maximalIdeal (Fix H)) (differentIdeal (Fix (D₀)) (Fix H)) : ℤ)
        + 1 - (maximalIdeal (Fix H)).ramificationIdx (Fix (D₀))) =
    ∑ i ∈ Finset.range m, ((Nat.card (ramificationGroup (D₀) (O) (i+1:ℕ)) : ℤ) -
        Nat.card ((ramificationGroup (D₀) (O) (i+1:ℕ)).subgroupOf H)) := by
  let := TauCeti.fixedPointsSubalgebraAlgebra ℤ (↥(O)) H
  have := TauCeti.faithfulSMul_fixedPoints_subalgebra ℤ (↥(O)) H
  have := TauCeti.isScalarTower_fixedPoints_subalgebra ℤ (↥(O)) H
  have := TauCeti.FixedPoints.moduleFinite_subalgebra_of_isDiscreteValuationRing ℤ (↥(O)) H
  let I (i : ℕ) := ramificationGroup (D₀) (O) (i:ℤ)
  let J (i : ℕ) := (I i).subgroupOf H
  have comm (G : Subgroup (D₀)) : SMulCommClass G (Fix G) (O) := ⟨fun g b a ↦ by
    change g • (b.val*a) = b.val*(g • a)
    rw [smul_mul',show g • b.val = b.val from b.property g]⟩
  have := comm H
  have : SMulCommClass (D₀) (Fix (D₀)) (O) := ⟨fun g b a ↦ by
    change g • (b.val*a) = b.val*(g • a)
    rw [smul_mul',show g • b.val = b.val from b.property g]⟩
  have h0 : Nat.card (J 0) = (maximalIdeal (O)).ramificationIdx (Fix H) := by
    have := zero_eq_e (↥(Fix H)) (↥(O)) H (subgroupFixedResidue_surjective w H)
    simpa only [J,I, Nat.cast_zero,subgroupOf_ramificationGroup] using this
  have allOnto : Function.Surjective (ResidueField.map (algebraMap (Fix (D₀)) (O))) := by
    let b := placeInclusion (F := F) (O)
    have onto := (IsAlgClosed.ringHom_bijective_of_isIntegral _ (placeResidueMap_isIntegral (F := F) (O))).surjective
    intro z
    obtain ⟨t,ht⟩ := onto z
    obtain ⟨u,rfl⟩ := residue_surjective t
    exact ⟨residue _ (⟨b u, fun g ↦ Subtype.ext (g.val.commutes (u : F))⟩ : Fix (D₀)),ht⟩
  have d0 : Nat.card (I 0) = (maximalIdeal (O)).ramificationIdx (Fix (D₀)) :=
    zero_eq_e (↥(Fix (D₀))) (↥(O)) (D₀) allOnto
  have hindex := Ideal.ramificationIdx_tower (R := ↥(Fix (D₀))) (q := maximalIdeal (Fix H)) (r := maximalIdeal (O))
  have hi := subgroupQuotientDifferent_tower w H
  change _ + (∑ᶠ i, (Nat.card (J i) - 1)) = (∑ᶠ i, (Nat.card (I i) - 1)) at hi
  have nI (i) (h : m+1 ≤ i) : I i = ⊥ := stop i h
  have nj (i) (h : m+1 ≤ i) : Nat.card (J i) - 1 = 0 := by
    rw [show J i = (I i).subgroupOf H from rfl,nI i h,Subgroup.bot_subgroupOf,Subgroup.card_bot]
  have ni (i) (h : m+1 ≤ i) : Nat.card (I i) - 1 = 0 := by rw [nI i h,Subgroup.card_bot]
  rw [truncateHilbert _ m nj,truncateHilbert _ m ni] at hi
  have rep (L : ℕ → Type) [∀ i, Finite (L i)] [∀ i, Nonempty (L i)] :
      ((Nat.card (L 0) - 1 + ∑ i ∈ Finset.range m, (Nat.card (L (i+1))-1) : ℕ) : ℤ) =
        ((Nat.card (L 0) : ℤ)-1) + ∑ i ∈ Finset.range m, ((Nat.card (L (i+1)) : ℤ)-1) := by
    simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_sub (Nat.card_pos : 0 < Nat.card _),Nat.cast_one]
  have hcast := congrArg (Nat.cast : ℕ → ℤ) hi
  rw [Nat.cast_add,rep (fun i ↦ ↥(J i)),rep (fun i ↦ ↥(I i)),h0,d0,hindex] at hcast
  change _ = ∑ i ∈ Finset.range m, ((Nat.card (I (i+1)) : ℤ) - Nat.card (J (i+1)))
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,Nat.cast_mul] at hcast ⊢
  linarith only [hcast]

end DimensionGrowth.Fourier
