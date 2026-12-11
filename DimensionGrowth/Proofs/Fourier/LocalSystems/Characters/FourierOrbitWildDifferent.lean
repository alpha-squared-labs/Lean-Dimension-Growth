/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCommonPermutationDifferent
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierPermutationDifferentEquality
import TauCeti.RingTheory.Valuation.RamificationGroup
import TauCeti.RingTheory.Valuation.Surjective
import TauCeti.Algebra.GroupWithZero.Range

/-! One local wild different for every decomposition-group orbit of sheets. -/
public noncomputable section
open IsLocalRing TauCeti.IsLocalRing
open scoped WithZero Classical ENNReal IntermediateField
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity FixedSquareEllipticOpen
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private theorem card_stab_inter_smul {G X : Type} [Group G] [MulAction G X]
    (I : Subgroup G) [I.Normal] (g : G) (x : X) :
    Nat.card (I.subgroupOf (MulAction.stabilizer G x)) =
      Nat.card (I.subgroupOf (MulAction.stabilizer G (g • x))) := by
  let e := MulAction.stabilizerEquivStabilizer (G := G) (a := x) (g := g) rfl
  apply Nat.card_congr
  refine e.toEquiv.subtypeEquiv fun t ↦ ?_
  change t.val ∈ I ↔ (e t).val ∈ I
  rw [show (e t).val = MulAut.conj g t.val from MulAction.stabilizerEquivStabilizer_apply _ _]
  constructor
  · intro ht
    exact (inferInstance : I.Normal).conj_mem _ ht g
  · intro ht
    simpa [MulAut.conj_apply,mul_assoc] using (inferInstance : I.Normal).conj_mem _ ht g⁻¹

private theorem weighted_sum_orbits {G X : Type} [Group G] [Finite G] [MulAction G X] [Fintype X]
    [Fintype (Quotient (MulAction.orbitRel G X))] (f v : X → ℝ)
    (constant : ∀ (g : G) (x : X), f (g • x) = f x)
    (fac : ∀ x, f x = (Nat.card (MulAction.stabilizer G x) : ℝ) * v x) :
    ∑ x, f x = (Nat.card G : ℝ) * ∑ a : Quotient (MulAction.orbitRel G X), v a.out := by
  let U := Quotient (MulAction.orbitRel G X)
  let e := MulAction.selfEquivSigmaOrbits G X
  let (a : U) : Fintype (MulAction.orbit G a.out) := Fintype.ofFinite _
  calc
    ∑ x, f x = ∑ s : Σ a : U, MulAction.orbit G a.out, f s.2.val :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    _ = _ := by
      rw [Fintype.sum_sigma, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      have val (s : MulAction.orbit G a.out) : f s.val = f a.out := by
        obtain ⟨g,h⟩ := s.property
        rw [←h,constant]
      simp only [val,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [fac,←mul_assoc]
      congr 1
      exact_mod_cast (show Fintype.card (MulAction.orbit G a.out) * Nat.card (MulAction.stabilizer G a.out) = Nat.card G by
        simpa only [Nat.card_prod, ← Nat.card_eq_fintype_card] using Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G a.out))

variable {F N : Type} [Field F] [Field N] [Algebra F N] [FiniteDimensional F N] (w : Valuation N ℤᵐ⁰)
local notation "O" => w.valuationSubring
local notation "D₀" => (O).decompositionSubgroup F
local notation "Fix" H:arg => FixedPoints.subalgebra ℤ (↥(O)) H
local notation "I₀" i:arg => ramificationGroup (D₀) (O) (i:ℤ)

/-- The wild different of the selected local subgroup quotient. -/
def subgroupWildDifferent (normalized : Function.Surjective w) (H : Subgroup (D₀)) : ℤ :=
  have : Nontrivial w.valueGroup := w.nontrivial_valueGroup_of_surjective normalized
  have : IsDiscreteValuationRing (O) := w.valuationSubring_isDiscreteValuationRing
  let := TauCeti.fixedPointsSubalgebraAlgebra ℤ (↥(O)) H
  letI := TauCeti.faithfulSMul_fixedPoints_subalgebra ℤ (↥(O)) H
  letI : Module.IsTorsionFree (Fix (D₀)) (Fix H) := FaithfulSMul.to_isTorsionFree _ _
  (multiplicity (maximalIdeal (Fix H)) (differentIdeal (Fix (D₀)) (Fix H)) : ℤ)
    + 1 - (maximalIdeal (Fix H)).ramificationIdx (Fix (D₀))

variable [closed : IsAlgClosed (ResidueField (w.valuationSubring.comap (algebraMap F N)))]
include closed in
/-- Geometric residue makes the weight of a sheet precisely its stabilizer order. -/
theorem weightedSubgroupWildDifferent_eq (nw : Function.Surjective w) (H : Subgroup (D₀)) :
    weightedSubgroupWildDifferent w nw H = Nat.card H * subgroupWildDifferent w nw H := by
  have : Nontrivial w.valueGroup := w.nontrivial_valueGroup_of_surjective nw
  have : IsDiscreteValuationRing (O) := w.valuationSubring_isDiscreteValuationRing
  have : SMulCommClass H (Fix H) (O) := ⟨fun g b a ↦ by
    change g • (b.val*a) = b.val*(g • a)
    rw [smul_mul',show g • b.val = b.val from b.property g]⟩
  have : Algebra.IsSeparable (ResidueField (Fix H)) (ResidueField (O)) :=
    ⟨fun t ↦ by obtain ⟨u,rfl⟩ := subgroupFixedResidue_surjective w H t; exact isSeparable_algebraMap u⟩
  have ram := natCard_ramificationGroup_zero (A := ↥(Fix H)) (B := ↥(O)) (G := H)
  rw [←subgroupOf_ramificationGroup (D₀) (O) H,ramificationGroup_zero_eq_inertiaSubgroup,
    inertia_eq_top_of_closed_residue,Subgroup.top_subgroupOf,Subgroup.card_top] at ram
  exact congrArg (fun n : ℕ ↦ (n : ℤ) * subgroupWildDifferent w nw H) ram.symm

/-- The conductor of a permutation representation equals the sum, over its
decomposition-group orbits, of the actual unweighted wild different of the local subgroup DVR. -/
theorem quotientPermutationSwan_eq_orbitDifferents (nw : Function.Surjective w)
    (S X : Type) [Field S] [MulAction (Gal(N/F)) X] [Fintype X]
    [Fintype (Quotient (MulAction.orbitRel (D₀) X))] :
    (quotientUpperSwan F w (sheetPermutationAction S (Gal(N/F)) X)).toReal =
      ∑ t : Quotient (MulAction.orbitRel (D₀) X), (subgroupWildDifferent w nw
        (MulAction.stabilizer (D₀) t.out) : ℝ) := by
  have : Nontrivial w.valueGroup := w.nontrivial_valueGroup_of_surjective nw
  have : IsDiscreteValuationRing (O) := w.valuationSubring_isDiscreteValuationRing
  obtain ⟨m,hm⟩ := exists_forall_ramificationGroup_eq_bot (D₀) (O)
  have stop (i : ℕ) (le : m.toNat + 1 ≤ i) := hm i (by omega)
  let J (t : X) := MulAction.stabilizer (D₀) t
  let f (t : X) : ℝ := weightedSubgroupWildDifferent w nw (J t)
  let v (t : X) : ℝ := subgroupWildDifferent w nw (J t)
  have ce (g : (D₀)) (t : X) : f (g • t) = f t := by
    have eq (s : X) : weightedSubgroupWildDifferent w nw (J s) =
      ∑ i ∈ Finset.range m.toNat, ((Nat.card (I₀ (i+1:ℕ)) : ℤ) - Nat.card ((I₀ (i+1:ℕ)).subgroupOf (J s))) :=
      subgroupQuotientWildDifferent w _ stop (J s)
    dsimp only [f]
    rw [eq,eq]
    apply congrArg
    apply Finset.sum_congr rfl
    intro i _
    rw [show Nat.card ((I₀ (i+1:ℕ)).subgroupOf (J (g • t))) = Nat.card ((I₀ (i+1:ℕ)).subgroupOf (J t)) from
      (card_stab_inter_smul (I₀ (i+1:ℕ)) g t).symm]
  have fac (t : X) : f t = (Nat.card (J t) : ℝ) * v t := by
    dsimp only [f,v]
    exact_mod_cast weightedSubgroupWildDifferent_eq w nw (J t)
  have h := (quotientPermutationSwan_eq_sheetDifferents w nw S X).trans (weighted_sum_orbits f v ce fac)
  exact mul_left_cancel₀ (by exact_mod_cast (Nat.card_pos (α := ↥(D₀))).ne') h

end DimensionGrowth.Fourier
