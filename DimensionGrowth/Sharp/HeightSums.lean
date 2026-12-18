/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.Statements
import Mathlib.Tactic

/-! Estimates with constants independent of the finite subfamily.
The outer tail is split at 4D, the initial segment at D/2. -/
public noncomputable section
open scoped Classical
namespace DimensionGrowth
variable {α : Type*}

theorem heightTail {H : ℝ} (hp : 0 < H) (h : α → ℝ) (S : Set α)
    (count : ∀ R ≥ (1:ℝ), CardBound {x ∈ S | h x ≤ R} (H*Real.sqrt R))
    (D : ℝ) (hd : 1 ≤ D) (T : Finset α) (ht : ∀ x ∈ T, x ∈ S ∧ D < h x) :
    ∑ x ∈ T, (h x)⁻¹ ≤ 4*H/Real.sqrt D := by
  obtain ⟨N,cap⟩ := pow_unbounded_of_one_lt (∑ x ∈ T, h x) (by norm_num : (1:ℝ) < 4)
  have top : ∀ x ∈ T, h x ≤ (4:ℝ)^N*D := fun x hx ↦
    (Finset.single_le_sum (fun y hy ↦ (zero_le_one.trans hd).trans (ht y hy).2.le) hx).trans (cap.le.trans (le_mul_of_one_le_right (by positivity) hd))
  clear cap
  induction N generalizing D T with
  | zero =>
    have empty : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx ↦
      (ht x hx).2.not_ge ((top x hx).trans (by simp)))
    rw [empty,Finset.sum_empty]
    positivity
  | succ N ih =>
    have dp := zero_lt_one.trans_le hd
    let A := T.filter fun x ↦ h x ≤ 4*D
    let B := T.filter fun x ↦ ¬h x ≤ 4*D
    have split : (∑ x ∈ A, (h x)⁻¹) + (∑ x ∈ B, (h x)⁻¹) = ∑ x ∈ T, (h x)⁻¹ :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have big : 1 ≤ 4*D := by linarith
    have inside : ↑A ⊆ {x ∈ S | h x ≤ 4*D} := by
      intro x hx
      obtain ⟨mem,size⟩ := Finset.mem_filter.mp hx
      exact ⟨(ht x mem).1,size⟩
    have size : (A.card:ℝ) ≤ H*Real.sqrt (4*D) := by
      simpa using (Nat.cast_le.mpr (Set.ncard_le_ncard inside (count _ big).1)).trans (count _ big).2
    have sq : Real.sqrt (4*D) = 2*Real.sqrt D := by rw [Real.sqrt_mul (by norm_num)]; norm_num
    have first : (∑ x ∈ A, (h x)⁻¹) ≤ 2*H/Real.sqrt D := calc
      _ ≤ ∑ _x ∈ A, D⁻¹ := Finset.sum_le_sum fun x hx ↦
        inv_anti₀ dp (ht x (Finset.mem_filter.mp hx).1).2.le
      _ = (A.card:ℝ)*D⁻¹ := by simp
      _ ≤ H*Real.sqrt (4*D)*D⁻¹ := mul_le_mul_of_nonneg_right size (by positivity)
      _ = _ := by
        rw [sq]
        field_simp
        ring_nf
        rw [Real.sq_sqrt dp.le]
    have rest : ∑ x ∈ B, (h x)⁻¹ ≤ 4*H/Real.sqrt (4*D) := by
      exact ih (4*D) big B (by
        intro x hx
        obtain ⟨xt,xb⟩ := Finset.mem_filter.mp hx
        exact ⟨(ht x xt).1,lt_of_not_ge xb⟩) (by
          intro x hx
          exact (top x (Finset.mem_filter.mp hx).1).trans_eq (by rw [pow_succ,mul_assoc]))
    rw [←split]
    apply (add_le_add first rest).trans_eq
    rw [sq]
    ring

end DimensionGrowth
