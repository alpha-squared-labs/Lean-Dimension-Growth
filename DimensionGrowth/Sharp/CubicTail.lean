/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.CappedSurface
import Mathlib.Tactic

/-! Sum the cubic divisor tail in the original Plücker height. The cutoff
is written as a cube, including values strictly below height one. -/
public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth.SharpCaps

theorem cubicTail {α : Type*} {H : ℝ} (hp : 0 < H) (h : α → ℝ) (S : Set α)
    (count : ∀ R > (0:ℝ), CardBound {x ∈ S | h x ≤ R^3} (H*R^2))
    (D : ℝ) (hd : 0 < D) (T : Finset α) (ht : ∀ x ∈ T, x ∈ S ∧ D^3 < h x) :
    ∑ x ∈ T, (h x)⁻¹ ≤ 8*H/D := by
  obtain ⟨N,cap⟩ := pow_unbounded_of_one_lt ((∑ x ∈ T, h x)/D^3) (by norm_num : (1:ℝ)<8)
  have top : ∀ x ∈ T, h x ≤ (8:ℝ)^N*D^3 := fun x hx ↦
    (Finset.single_le_sum (fun y hy ↦ (pow_nonneg hd.le _).trans (ht y hy).2.le) hx).trans
      ((div_lt_iff₀ (by positivity)).mp cap).le
  clear cap
  induction N generalizing D T with
  | zero =>
    have empty : T = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦
      (ht x hx).2.not_ge ((top x hx).trans (by simp))
    rw [empty,Finset.sum_empty]
    positivity
  | succ N ih =>
    let A := T.filter fun x ↦ h x ≤ (2*D)^3
    let B := T.filter fun x ↦ ¬h x ≤ (2*D)^3
    have split : (∑ x ∈ A, (h x)⁻¹) + (∑ x ∈ B, (h x)⁻¹) = ∑ x ∈ T, (h x)⁻¹ :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have inside : ↑A ⊆ {x ∈ S | h x ≤ (2*D)^3} := fun x hx ↦
      ⟨(ht x (Finset.mem_filter.mp hx).1).1,(Finset.mem_filter.mp hx).2⟩
    have size : (A.card:ℝ) ≤ H*(2*D)^2 := by
      simpa using ((count (2*D) (by positivity)).subset inside).2
    have first : ∑ x ∈ A, (h x)⁻¹ ≤ 4*H/D := calc
      _ ≤ ∑ _x ∈ A, (D^3)⁻¹ := Finset.sum_le_sum fun x hx ↦
        inv_anti₀ (by positivity) (ht x (Finset.mem_filter.mp hx).1).2.le
      _ = (A.card:ℝ)*(D^3)⁻¹ := by simp
      _ ≤ H*(2*D)^2*(D^3)⁻¹ := mul_le_mul_of_nonneg_right size (by positivity)
      _ = _ := by field_simp; ring
    have rest := ih (2*D) (by positivity) B (fun x hx ↦
      ⟨(ht x (Finset.mem_filter.mp hx).1).1,lt_of_not_ge (Finset.mem_filter.mp hx).2⟩)
      (fun x hx ↦ (top x (Finset.mem_filter.mp hx).1).trans_eq (by rw [pow_succ]; ring))
    rw [←split]
    exact (add_le_add first rest).trans_eq (by ring)

theorem cubicDivisorCount (K : Type) [Field K] [NumberField K] (d : ℕ) :
    ∃ H > (0:ℝ), ∀ F : Poly K (d+3), geoForm 3 F → ∀ R > (0:ℝ),
      CardBound {U ∈ linearDivisors F | planeHeight U ≤ R^3} (H*R^2) := by
  obtain ⟨H,hH,base⟩ := Result.sharpLinearDivisors K d 3 (by decide)
  refine ⟨H,hH,?_⟩
  intro F geo R hr
  by_cases h : 1 ≤ R^3
  · have bd := base F geo (R^3) h
    rw [←Real.rpow_natCast_mul hr.le,show (↑(3:ℕ):ℝ)*(2/(↑(3:ℕ):ℝ)) = 2 by norm_num,
      Real.rpow_two] at bd
    exact bd
  · have empty : {U ∈ linearDivisors F | planeHeight U ≤ R^3} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hu ↦ h ((Height.one_le_mulHeight _).trans hu.2)
    rw [empty]
    exact ⟨Set.finite_empty,by simp; positivity⟩

end DimensionGrowth.SharpCaps
