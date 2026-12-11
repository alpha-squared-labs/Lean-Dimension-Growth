/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Counting the active coordinates of a rectangular box and passing
from the width of the last nonzero coordinate to the target width. -/

public noncomputable section
open Module
namespace DimensionGrowth

/-- A uniform box supported on r specified coordinates costs at most
O_{K,m}(W^r), including the empty support. -/
theorem supportedIntegralBox_count (K : Type) [Field K] [NumberField K] {m : ℕ}
    (I : Finset (Fin m)) {W : ℝ} (unit : 1 ≤ W) :
    CardBound {y ∈ integralBox K m W | ∀ i ∉ I, y i = 0} (((3:ℝ)^finrank ℚ K)^m*W^I.card) := by
  classical
  have scalar := integralWidth_card K W unit
  let Z := scalar.1.toFinset
  let side (i : Fin m) : Finset K := if i ∈ I then Z else {0}
  let grid := Fintype.piFinset side
  have sub : {y ∈ integralBox K m W | ∀ i ∉ I, y i = 0} ⊆ (grid : Set (Vec K m)) := by
    intro y hy
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases active : i ∈ I
    · rw [show side i = Z by simp [side, active]]
      exact scalar.1.mem_toFinset.mpr ⟨hy.1.1 i,hy.1.2 i⟩
    · simp [side, active, hy.2 i active]
  have count : grid.card = Z.card^I.card := by
    rw [show grid = _ from rfl, Fintype.card_piFinset, ← Finset.prod_subset (Finset.subset_univ I)
      (f := fun i ↦ (side i).card) (fun i _ out ↦ by simp [side,out])]
    calc
      _ = ∏ _i ∈ I, Z.card := Finset.prod_congr rfl fun i hi ↦ by simp [side,hi]
      _ = _ := by simp
  refine ⟨grid.finite_toSet.subset sub, (Nat.cast_le.mpr (Set.ncard_le_ncard sub grid.finite_toSet)).trans ?_⟩
  rw [Set.ncard_coe_finset, count, Nat.cast_pow]
  have size : (Z.card:ℝ) ≤ (3:ℝ)^finrank ℚ K*W := by
    simpa only [Z, ← Set.ncard_eq_toFinset_card] using scalar.2
  calc
    _ ≤ ((3:ℝ)^finrank ℚ K*W)^I.card := pow_le_pow_left₀ (Nat.cast_nonneg _) size _
    _ ≤ _ := by rw [mul_pow]; gcongr; exacts [one_le_pow₀ (by norm_num), by simpa using I.card_le_univ]

/-- A point supported on the sides at least R has at most r free
coordinates there. The lesser of the uniform exponent u and r gives
the required saving at every t ≤ R. -/
theorem rectangularWidthBudget {m : ℕ} (T : Vec ℝ m) {t R u : ℝ}
    (unit : 1 ≤ t) (pivot : t ≤ R) (sides : ∀ i, t ≤ T i) :
    let I := Finset.univ.filter (fun i ↦ R ≤ T i)
    R^(min u (I.card:ℝ)) * (∏ i, max 1 (T i/R)) ≤ t^u * ∏ i, T i/t := by
  classical
  intro I
  let v := min u (I.card:ℝ)
  have pt := zero_lt_one.trans_le unit
  have pr := pt.trans_le pivot
  have active (i) : i ∈ I ↔ R ≤ T i := by simp [I]
  have geometric : (∏ i, max 1 (T i/R)) = ∏ i ∈ I, T i/R := by
    rw [← Finset.prod_subset (Finset.subset_univ I) (f := fun i ↦ max 1 (T i/R))
      (fun i _ h ↦ max_eq_left ((div_le_one pr).mpr (le_of_not_ge (mt (active i).mpr h))))]
    exact Finset.prod_congr rfl fun i hi ↦ max_eq_right ((one_le_div pr).mpr ((active i).mp hi))
  have prod (s : ℝ) (hs : s ≠ 0) : (∏ i ∈ I, T i/s) * s^I.card = ∏ i ∈ I, T i := by
    rw [Finset.prod_div_distrib, Finset.prod_const, div_mul_cancel₀ _ (pow_ne_zero _ hs)]
  have levels : (R/t)^I.card * (∏ i ∈ I, T i/R) = ∏ i ∈ I, T i/t := by
    rw [div_pow, div_mul_eq_mul_div, mul_comm (R^I.card), prod R pr.ne', Finset.prod_div_distrib, Finset.prod_const]
  have grow : (R/t)^v ≤ (R/t)^I.card := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ((one_le_div pt).mpr pivot) (min_le_right ..)
  have total : (∏ i ∈ I, T i/t) ≤ ∏ i, T i/t := Finset.prod_le_prod_of_subset_of_one_le₀
    (Finset.subset_univ I) (fun i _ ↦ (div_pos (pt.trans_le (sides i)) pt).le)
    (fun i _ _ ↦ (one_le_div pt).mpr (sides i))
  rw [geometric]
  calc
    _ = (t^v*(R/t)^v) * (∏ i ∈ I, T i/R) := by
      rw [← Real.mul_rpow pt.le (div_nonneg pr.le pt.le), mul_div_cancel₀ _ pt.ne']
    _ ≤ (t^u*(R/t)^I.card) * (∏ i ∈ I, T i/R) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (Real.rpow_le_rpow_of_exponent_le unit (min_le_left ..)) grow
        (Real.rpow_nonneg (div_nonneg pr.le pt.le) _) (Real.rpow_nonneg pt.le _))
        (Finset.prod_nonneg fun i _ ↦ div_nonneg (pt.trans_le (sides i)).le pr.le)
    _ ≤ _ := by rw [mul_assoc, levels]; exact mul_le_mul_of_nonneg_left total (Real.rpow_nonneg pt.le _)

end DimensionGrowth
