/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.RationalLattice
import Mathlib.NumberTheory.NumberField.House

/-! Restriction of scalars in integral-basis coordinates. The original
relative K-width is the degree power of the archimedean width. -/

@[expose] public noncomputable section
open Module NumberField
open scoped BigOperators

namespace DimensionGrowth

variable (K : Type) [Field K] [NumberField K]

/-- One integral basis of the fixed field, indexed by its degree. -/
def fieldIntegralBasis : Basis (Fin (finrank ℚ K)) ℚ K :=
  (integralBasis K).reindex (Fintype.equivFinOfCardEq (finrank_eq_card_basis (integralBasis K)).symm)

theorem fieldIntegralBasis_integral (j) : IsIntegral ℤ (fieldIntegralBasis K j) := by
  unfold fieldIntegralBasis
  rw [Basis.reindex_apply, integralBasis_apply]
  exact RingOfIntegers.isIntegral_coe _

/-- Read rational coordinates in blocks of field degree, one block per
original coordinate. -/
def expandFieldCoordinates (n : ℕ) : Vec ℚ (n * finrank ℚ K) ≃ₗ[ℚ] Vec K n :=
  LinearEquiv.funCongrLeft ℚ ℚ finProdFinEquiv ≪≫ₗ
    LinearEquiv.curry ℚ ℚ (Fin n) (Fin (finrank ℚ K)) ≪≫ₗ
    LinearEquiv.piCongrRight fun _ ↦ (fieldIntegralBasis K).equivFun.symm

theorem expandFieldCoordinates_apply {n} (x : Vec ℚ (n * finrank ℚ K)) (j : Fin n) :
    expandFieldCoordinates K n x j = ∑ k, x (finProdFinEquiv (j, k)) • fieldIntegralBasis K k := by
  exact (fieldIntegralBasis K).equivFun_symm_apply (fun k ↦ x (finProdFinEquiv (j, k)))

/-- The rational plane obtained by writing every K-coordinate in the fixed integral basis. -/
def scalarRestriction {n} (U : Submodule K (Vec K n)) : Submodule ℚ (Vec ℚ (n * finrank ℚ K)) :=
  (U.restrictScalars ℚ).comap (expandFieldCoordinates K n).toLinearMap

theorem scalarRestriction_rank {n} (U : Submodule K (Vec K n)) :
    finrank ℚ (scalarRestriction K U) = finrank K U * finrank ℚ K := by
  exact ((expandFieldCoordinates K n).ofSubmodule' (U.restrictScalars ℚ)).finrank_eq.trans
    ((finrank_mul_finrank ℚ K U).symm.trans (mul_comm ..))

/-- The constant converting a rational box into the original box is
independent of both the plane and the number of coordinates. -/
theorem scalarBox_expansion :
    ∃ c ≥ (1 : ℝ), ∀ (n : ℕ) (x : Vec ℚ (n * finrank ℚ K)) (T : ℝ),
      0 ≤ T → x ∈ integralBox ℚ _ T →
      expandFieldCoordinates K n x ∈ integralBox K n ((c * T) ^ finrank ℚ K) := by
  classical
  let b := fieldIntegralBasis K
  let S (v : InfinitePlace K) := ∑ i, v (b i)
  have hS (v) : 0 ≤ S v := Finset.sum_nonneg fun _ _ ↦ apply_nonneg ..
  let c := 1 + ∑ v, S v
  have maxS (v) : S v ≤ c := (Finset.single_le_sum (fun w _ ↦ hS w) (Finset.mem_univ v)).trans
    (le_add_of_nonneg_left zero_le_one)
  refine ⟨c, le_add_of_nonneg_right (Finset.sum_nonneg (fun v _ ↦ hS v)), ?_⟩
  intro n x T hT hx
  constructor
  · intro j
    rw [expandFieldCoordinates_apply]
    apply (integralClosure ℤ K).sum_mem
    intro k _
    rw [Algebra.smul_def]
    exact (hx.1 _ |>.map (IsScalarTower.toAlgHom ℤ ℚ K)).mul (fieldIntegralBasis_integral K k)
  · intro j v
    rw [expandFieldCoordinates_apply]
    apply pow_le_pow_left₀ (apply_nonneg v _)
    calc
      _ ≤ ∑ k, v (x (finProdFinEquiv (j, k)) • b k) := v.val.sum_le ..
      _ ≤ ∑ k, v (b k) * T := Finset.sum_le_sum fun k _ ↦ by
        rw [Algebra.smul_def, map_mul, mul_comm]
        apply mul_le_mul_of_nonneg_left _ (apply_nonneg ..)
        have h := hx.2 (finProdFinEquiv (j, k)) Rat.infinitePlace
        change v ((x (finProdFinEquiv (j, k)) : ℚ) : K) ≤ T
        rw [InfinitePlace.map_ratCast, ← Rat.norm_cast_real, Real.norm_eq_abs]
        simpa only [finrank_self, pow_one, Rat.infinitePlace_apply, Rat.cast_abs] using h
      _ = S v * T := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (maxS v) hT

/-- For index i, the first d*i+1 rational directions cannot fit in a
K-space of dimension i. Here d is the field degree. -/
private theorem scalarRestriction_rank_in_box {n} (U : Submodule K (Vec K n)) {T Z : ℝ}
    (box : ∀ x ∈ integralBox ℚ (n * finrank ℚ K) T,
      expandFieldCoordinates K n x ∈ integralBox K n Z) :
    finrank ℚ (integralBoxSpan (scalarRestriction K U) T) ≤
      finrank ℚ K * finrank K (integralBoxSpan U Z) := by
  let E := expandFieldCoordinates K n
  let V := integralBoxSpan (scalarRestriction K U) T
  let W := integralBoxSpan U Z
  have le : V.map E.toLinearMap ≤ W.restrictScalars ℚ := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    exact fun x hx ↦ Submodule.subset_span ⟨hx.1, box x hx.2⟩
  rw [finrank_mul_finrank]
  exact (E.submoduleMap V).finrank_eq.le.trans (Submodule.finrank_mono le)

/-- Over any fixed field, the product of the K-minima is bounded by
the product of the rational minima of the restriction of scalars. -/
theorem scalarRestriction_minima (n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ U : Submodule K (Vec K n),
      (∏ i : Fin (finrank K U), relMinimum U (i.val + 1)) ≤
        C * ∏ j : Fin (finrank ℚ (scalarRestriction K U)), relMinimum (scalarRestriction K U) (j.val + 1) := by
  classical
  obtain ⟨c, hc, box⟩ := scalarBox_expansion K
  let d := finrank ℚ K
  have hd : 0 < d := finrank_pos
  have twoC : 1 ≤ c * 2 := by linarith
  refine ⟨((c * 2) ^ d) ^ n, one_le_pow₀ (one_le_pow₀ twoC), ?_⟩
  intro U
  let r := finrank K U
  let V := scalarRestriction K U
  have dim : finrank ℚ V = r * d := scalarRestriction_rank K U
  let ord : Fin r × Fin d ≃ Fin (finrank ℚ V) := finProdFinEquiv.trans (finCongr dim.symm)
  let ν (i : Fin (finrank ℚ V)) := relMinimum V (i.val + 1)
  let first (i : Fin r) := ord (i, ⟨0, hd⟩)
  have posν (j) : 0 < ν j := zero_lt_one.trans_le (relMinimum_one_le V (by omega) j.isLt)
  have bound (i : Fin r) :
      relMinimum U (i.val + 1) ≤ (c * 2) ^ d * ∏ j : Fin d, ν (ord (i, j)) := by
    let T := 2 * ν (first i)
    have posT : 0 < T := mul_pos (by norm_num) (posν _)
    have start : (first i).val = d * i.val := by dsimp [first, ord, finProdFinEquiv]; omega
    have low := rank_of_relMinimum_lt V (j := (first i).val + 1) (first i).isLt
      (show relMinimum V ((first i).val + 1) < T by change ν _ < 2 * ν _; linarith [posν (first i)])
    have high := scalarRestriction_rank_in_box K U (fun x hx ↦ box n x T posT.le hx)
    change finrank ℚ (integralBoxSpan V T) ≤ d * finrank K (integralBoxSpan U ((c * T) ^ d)) at high
    have rank : i.val + 1 ≤ finrank K (integralBoxSpan U ((c * T) ^ d)) := by
      by_contra! h
      have h' := Nat.mul_le_mul_left d (Nat.le_of_lt_succ h)
      rw [start] at low
      omega
    calc
      _ ≤ (c * T) ^ d := relMinimum_le_of_rank U (pow_nonneg (mul_nonneg (zero_le_one.trans hc) posT.le) _) rank
      _ = (c * 2) ^ d * (ν (first i)) ^ d := by rw [← mul_pow, mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans twoC) _)
        rw [← Fin.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ (posν _).le) fun j _ ↦
          relMinimum_mono V (by change 0 + d * i.val + 1 ≤ j.val + d * i.val + 1; omega) (ord (i, j)).isLt
  calc
    _ ≤ ∏ i : Fin r, ((c * 2) ^ d * ∏ j : Fin d, ν (ord (i, j))) :=
      Finset.prod_le_prod₀ (fun i _ ↦ zero_le_one.trans (relMinimum_one_le U (by omega) i.isLt)) (fun i _ ↦ bound i)
    _ = ((c * 2) ^ d) ^ r * ∏ j, ν j := by
      rw [Finset.prod_mul_distrib, Fin.prod_const, ← Fintype.prod_prod_type (fun p ↦ ν (ord p)), Equiv.prod_comp ord ν]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ twoC)
      ((Submodule.finrank_le U).trans_eq (Module.finrank_fin_fun K))) (Finset.prod_nonneg fun j _ ↦ (posν j).le)

end DimensionGrowth
