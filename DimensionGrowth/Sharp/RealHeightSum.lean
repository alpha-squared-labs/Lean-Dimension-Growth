/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ExactMoment
public import DimensionGrowth.Sharp.QuarticSlice
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.LineCount
import Mathlib.Tactic

/-! Summation of reciprocal heights below a cutoff in the superlinear
case. The counting premise is only used at heights up to the cutoff. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth

theorem heightInitialReal {α : Type*} (k : ℝ) (hk : 0 < k) {H : ℝ} (hp : 0 < H)
    (h : α → ℝ) (one : ∀ x, 1 ≤ h x) (S : Set α) (D : ℝ) (hd : 1 ≤ D)
    (count : ∀ R, 1 ≤ R → R ≤ D → CardBound {x ∈ S | h x ≤ R} (H*R^(k+1)))
    (T : Finset α) (incl : ∀ x ∈ T, x ∈ S ∧ h x ≤ D) :
    ∑ x ∈ T, (h x)⁻¹ ≤ (2*(2:ℝ)^k⁻¹)*H*D^k := by
  let q := (2:ℝ)^k⁻¹
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) (by positivity)
  have qp := zero_lt_one.trans hq
  have power : q^k = 2 := Real.rpow_inv_rpow (by norm_num) hk.ne'
  obtain ⟨N,cap⟩ := pow_unbounded_of_one_lt D hq
  induction N generalizing D T with
  | zero => rw [pow_zero] at cap; linarith
  | succ N ih =>
    have dp := zero_lt_one.trans_le hd
    let A := T.filter fun x ↦ h x ≤ D/q
    let B := T.filter fun x ↦ ¬h x ≤ D/q
    have split : (∑ x ∈ A, (h x)⁻¹) + (∑ x ∈ B, (h x)⁻¹) = ∑ x ∈ T, (h x)⁻¹ :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have inside : ↑B ⊆ {x ∈ S | h x ≤ D} := fun _ hx ↦ incl _ (Finset.mem_filter.mp hx).1
    have size : (B.card:ℝ) ≤ H*D^(k+1) := by simpa using ((count _ hd le_rfl).subset inside).2
    have last : (∑ x ∈ B, (h x)⁻¹) ≤ q*H*D^k := calc
      _ ≤ ∑ _x ∈ B, (D/q)⁻¹ := Finset.sum_le_sum fun _ hx ↦
        inv_anti₀ (by positivity) (lt_of_not_ge (Finset.mem_filter.mp hx).2).le
      _ = (B.card:ℝ)*(D/q)⁻¹ := by simp
      _ ≤ H*D^(k+1)*(D/q)⁻¹ := mul_le_mul_of_nonneg_right size (by positivity)
      _ = _ := by rw [Real.rpow_add_one dp.ne']; field_simp
    have first : ∑ x ∈ A, (h x)⁻¹ ≤ q*H*D^k := by
      by_cases small : D/q < 1
      · have empty : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
          (fun x hx ↦ small.not_ge ((one x).trans (Finset.mem_filter.mp hx).2))
        rw [empty,Finset.sum_empty]
        positivity
      have bound := ih (D/q) (le_of_not_gt small)
        (fun R hr smallR ↦ count R hr (smallR.trans (div_le_self dp.le hq.le))) A
        (fun x hx ↦ ⟨(incl x (Finset.mem_filter.mp hx).1).1,(Finset.mem_filter.mp hx).2⟩)
        ((div_lt_iff₀ qp).mpr (by rw [pow_succ] at cap; exact cap))
      apply bound.trans
      rw [Real.div_rpow dp.le qp.le,power]
      change 2*q*H*(D^k/2) ≤ _
      exact le_of_eq (by ring)
    rw [←split]
    exact (add_le_add first last).trans_eq (by change _ = 2*q*H*D^k; ring)

end DimensionGrowth
