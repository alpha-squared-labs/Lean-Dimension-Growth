/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupWildDifferent
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierStabilizerOrbitDefect
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupPermutationEuler
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveLowerConductor
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierPermutationConductor
import TauCeti.RingTheory.Valuation.RamificationGroup
import TauCeti.RingTheory.Valuation.Surjective
import TauCeti.Algebra.GroupWithZero.Range

/-! The permutation Swan conductor on a common Galois field, expressed through
the actual different ideals of the local fixed rings for sheet stabilizers. -/
public noncomputable section
open IsLocalRing TauCeti.IsLocalRing
open scoped WithZero Classical ENNReal IntermediateField TensorProduct
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity FixedSquareEllipticOpen
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {F N : Type} [Field F] [Field N] [Algebra F N] (w : Valuation N ℤᵐ⁰)
local notation "O" => w.valuationSubring
local notation "D₀" => (O).decompositionSubgroup F
local notation "Fix" H:arg => FixedPoints.subalgebra ℤ (↥(O)) H
/-- Wild different of the subgroup-quotient DVR, weighted by the ramification
index of its inclusion in the top DVR. -/
def weightedSubgroupWildDifferent [FiniteDimensional F N] (normalized : Function.Surjective w) (H : Subgroup (D₀)) : ℤ :=
  have : Nontrivial w.valueGroup := w.nontrivial_valueGroup_of_surjective normalized
  have : IsDiscreteValuationRing (O) := w.valuationSubring_isDiscreteValuationRing
  let := TauCeti.fixedPointsSubalgebraAlgebra ℤ (↥(O)) H
  letI := TauCeti.faithfulSMul_fixedPoints_subalgebra ℤ (↥(O)) H
  letI : Module.IsTorsionFree (Fix (D₀)) (Fix H) := FaithfulSMul.to_isTorsionFree _ _
  ((maximalIdeal (O)).ramificationIdx (Fix H) : ℤ) *
    ((multiplicity (maximalIdeal (Fix H)) (differentIdeal (Fix (D₀)) (Fix H)) : ℤ)
      + 1 - (maximalIdeal (Fix H)).ramificationIdx (Fix (D₀)))

variable [FiniteDimensional F N]
local notation "I₀" i:arg => ramificationGroup (D₀) (O) (i:ℤ)

/-- Every wild permutation conductor equals the sum of the wild differents
of the sheet stabilizers, with the ramification indices clearing denominators. -/
theorem quotientPermutationSwan_eq_sheetDifferents
    (normalized : Function.Surjective w)
    [closed : IsAlgClosed (ResidueField (w.valuationSubring.comap (algebraMap F N)))]
    (S X : Type) [Field S] [MulAction (Gal(N/F)) X] [Fintype X] :
    (Nat.card (D₀) : ℝ) * (quotientUpperSwan F w (sheetPermutationAction S (Gal(N/F)) X)).toReal =
      ∑ t : X, (weightedSubgroupWildDifferent w normalized (MulAction.stabilizer (D₀) t) : ℝ) := by
  have : Nontrivial w.valueGroup := w.nontrivial_valueGroup_of_surjective normalized
  have : IsDiscreteValuationRing (O) := w.valuationSubring_isDiscreteValuationRing
  obtain ⟨m,hm⟩ := exists_lowerConductorCutoff (F := F) w normalized
  have bot : (I₀ (m:ℕ)) = ⊥ := by
    apply Subgroup.map_injective (D₀).subtype_injective
    rw [lowerGroup_eq_map, hm, Subgroup.map_bot]
  have stop (i : ℕ) (l : m+1 ≤ i) : (I₀ i) = ⊥ :=
    (ramificationGroup_antitone (D₀) (O) (show (m:ℤ) ≤ i by omega)).trans_eq bot |>.antisymm bot_le
  have numerator :
      ∑ i ∈ Finset.range m, (((Nat.card X : ℤ) - Nat.card (Quotient (MulAction.orbitRel (I₀ (i+1:ℕ)) X))) *
        Nat.card (I₀ (i+1:ℕ))) =
        ∑ t : X, weightedSubgroupWildDifferent w normalized (MulAction.stabilizer (D₀) t) := by
    simp_rw [lowerOrbitDefect_eq_sum_sheetDefects (G := ↥(D₀)) X]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    exact (subgroupQuotientWildDifferent w m stop (MulAction.stabilizer (D₀) t)).symm
  have orbits (i : ℕ) : Nat.card (Quotient (MulAction.orbitRel (lowerGroup F w i) X)) =
      Nat.card (Quotient (MulAction.orbitRel (I₀ i) X)) := by
    rw [← lowerGroup_eq_map]
    apply Nat.card_congr
    apply Quotient.congrRight
    intro a b
    constructor
    · rintro ⟨⟨u,v,hu,rfl⟩,e⟩
      exact ⟨⟨v,hu⟩,e⟩
    · rintro ⟨v,e⟩
      exact ⟨⟨v.val.val,v.val,v.property,rfl⟩,e⟩
  have bound (i : ℕ) : Nat.card (Quotient (MulAction.orbitRel (I₀ i) X)) ≤ Nat.card X :=
    Nat.card_le_card_of_surjective _ Quotient.mk_surjective
  have zero : (I₀ (0:ℕ)) = ⊤ := by
    rw [Nat.cast_zero,ramificationGroup_zero_eq_inertiaSubgroup,inertia_eq_top_of_closed_residue]
  have card₀ : Nat.card (D₀) = Nat.card (I₀ (0:ℕ)) := by rw [zero,Subgroup.card_top]
  let τ := sheetPermutationAction S (Gal(N/F)) X
  rw [quotientUpperSwan_eq_lowerConductorSum w τ m hm,
    lowerConductorSum_permutation w τ (LinearEquiv.refl S (X → S)) (fun _ _ _ ↦ rfl)]
  rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top),Finset.mul_sum]
  have eqnum := congrArg (Int.cast : ℤ → ℝ) numerator
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_sub,Int.cast_natCast] at eqnum
  rw [←eqnum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity),
    orbits, Nat.cast_sub (bound _),card₀]
  have nz : ((Nat.card (I₀ (0:ℕ)) : ℝ)) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  change _ * (_ * (_ / (Nat.card (I₀ (0:ℕ)) : ℝ))) = _
  field_simp

end DimensionGrowth.Fourier
