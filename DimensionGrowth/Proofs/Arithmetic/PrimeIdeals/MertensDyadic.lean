/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A finite dyadic summation bound for the norm cutoffs in the ideal
divisor identity. The field degree can make the exponent arbitrarily close
to one, so the constant is chosen after the exponent. -/

public noncomputable section
open Finset
open scoped BigOperators
namespace DimensionGrowth

/-- Linear growth of the total weight implies the same growth after
multiplying each summand by `(x / N i)^θ` for any fixed `0 ≤ θ < 1`. -/
theorem weightedNormCutoff {ι : Type*} (S : ℝ → Finset ι) (valid : ι → Prop)
    (N w : ι → ℝ) (mem : ∀ x i, i ∈ S x ↔ valid i ∧ N i ≤ x)
    (size : ∀ i, valid i → 1 ≤ N i) (weight : ∀ i, valid i → 0 ≤ w i)
    {D θ : ℝ} (hD : 0 ≤ D) (growth : ∀ x, 1 ≤ x → ∑ i ∈ S x, w i ≤ D*x)
    (hθ : 0 ≤ θ) (hlt : θ < 1) :
    ∃ C ≥ (0 : ℝ), ∀ x ≥ (0 : ℝ), ∑ i ∈ S x, w i * (x / N i)^θ ≤ C*x := by
  classical
  let b := (2 : ℝ)^θ
  have hb : 0 < b := Real.rpow_pos_of_pos zero_lt_two _
  have hb2 : b < 2 := (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt).trans_eq (Real.rpow_one _)
  let C := 2*b*D/(2-b)
  have hC : 0 ≤ C := div_nonneg (by positivity) (by linarith)
  have balance : b*(C/2+D) = C := by
    dsimp only [C]
    field_simp [sub_ne_zero.mpr hb2.ne']
    ring
  have below {x : ℝ} (hx : x < 1) : S x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨ok, le⟩ := (mem x i).mp hi
    exact hx.not_ge ((size i ok).trans le)
  have bound (k : ℕ) : ∀ x : ℝ, 0 ≤ x → 2*x ≤ 2^k →
      ∑ i ∈ S x, w i * (x/N i)^θ ≤ C*x := by
    induction k with
    | zero =>
      intro x hx range
      rw [pow_zero] at range
      rw [below (show x < 1 by linarith), sum_empty]
      exact mul_nonneg hC hx
    | succ k ih =>
      intro x hx range
      by_cases small : x < 1
      · rw [below small, sum_empty]
        exact mul_nonneg hC hx
      have hhalf : x/2 ≤ x := by linarith
      have cut : (S x).filter (fun i ↦ N i ≤ x/2) = S (x/2) := by
        ext i
        simp only [mem_filter, mem]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hhalf⟩, h.2⟩⟩
      have lower : ∑ i ∈ S (x/2), w i * (x/N i)^θ ≤ b*(C*(x/2)) := by
        calc _ = b * ∑ i ∈ S (x/2), w i * ((x/2)/N i)^θ := by
                rw [mul_sum]
                apply sum_congr rfl
                intro i hi
                have pos := (size i ((mem _ i).mp hi).1).trans' zero_le_one
                rw [show x/N i = 2*((x/2)/N i) by ring,
                  Real.mul_rpow zero_le_two (div_nonneg (by positivity) pos)]
                dsimp only [b]
                ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (ih (x/2) (by positivity)
            (by rw [pow_succ] at range; linarith)) hb.le
      have upper : ∑ i ∈ (S x).filter (fun i ↦ ¬ N i ≤ x/2), w i*(x/N i)^θ ≤ b*(D*x) := by
        calc _ ≤ ∑ i ∈ (S x).filter (fun i ↦ ¬ N i ≤ x/2), b*w i := by
                apply sum_le_sum
                intro i hi
                obtain ⟨hiS, outside⟩ := mem_filter.mp hi
                have ok := ((mem x i).mp hiS).1
                have pos := zero_lt_one.trans_le (size i ok)
                rw [mul_comm b]
                exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hx pos.le)
                  ((div_le_iff₀ pos).mpr (by linarith [lt_of_not_ge outside])) hθ) (weight i ok)
          _ ≤ b*(∑ i ∈ S x, w i) := by
                rw [← mul_sum]
                exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
                  (fun i hi _ ↦ weight i ((mem x i).mp hi).1)) hb.le
          _ ≤ _ := mul_le_mul_of_nonneg_left (growth x (le_of_not_gt small)) hb.le
      rw [← sum_filter_add_sum_filter_not (S x) (fun i ↦ N i ≤ x/2), cut]
      exact (add_le_add lower upper).trans_eq (by linear_combination x * balance)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2*x) (one_lt_two : (1:ℝ) < 2)
  exact bound k x hx hk.le

end DimensionGrowth
