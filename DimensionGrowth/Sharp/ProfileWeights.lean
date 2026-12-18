/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.RealHeightSum
public import DimensionGrowth.Sharp.RatioCover
import Mathlib.Tactic

/-! Keep a variable base in the ratios of the successive minima.
The inverse powers are summed on each profile before summing the profiles. -/
@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth.SharpBox

theorem ratios {r m : ℕ} {H b : ℝ} (hb : 1 < b) (large : H < b^m)
    (μ : Fin (r+1) → ℝ) (unit : 1 ≤ μ 0) (order : ∀ i, μ 0 ≤ μ i)
    (total : ∏ i, μ i ≤ H) :
    ∃ j : Fin (r+1) → Fin m, (∀ i, b^(j i).val*μ 0 ≤ μ i ∧ μ i ≤ b*b^(j i).val*μ 0) := by
  have pos := zero_lt_one.trans_le unit
  choose k lo hi using fun i ↦ exists_nat_pow_near ((one_le_div pos).mpr (order i)) hb
  have level (i) : k i < m := by
    have term : μ i ≤ ∏ j, μ j := by
      rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      exact le_mul_of_one_le_left (pos.le.trans (order i))
        (Finset.one_le_prod₀ fun t _ ↦ unit.trans (order t))
    by_contra! ge
    exact large.not_ge ((pow_le_pow_right₀ hb.le ge).trans
      ((lo i).trans ((div_le_self (pos.le.trans (order i)) unit).trans (term.trans total))))
  refine ⟨fun i ↦ ⟨k i,level i⟩,fun i ↦ ⟨(le_div_iff₀ pos).mp (lo i),?_⟩⟩
  simpa only [pow_succ'] using ((div_lt_iff₀ pos).mp (hi i)).le

theorem profileSum {ι : Type*} (T : Finset ι) (h : ι → ℝ) (p s H X : ℝ)
    (hp : 0 < p) (lt : p < s) (hh : 0 < H) (hx : 1 ≤ X)
    (range : ∀ x ∈ T, 1 ≤ h x ∧ h x ≤ X)
    (num : ∀ t, 1 ≤ t → t ≤ X → (((T.filter fun x ↦ h x ≤ t).card):ℝ) ≤ H*t^s) :
    ∑ x ∈ T, ((h x)^p)⁻¹ ≤ (2*(2:ℝ)^(s/p-1)⁻¹)*H*X^(s-p) := by
  let k := s/p-1
  have hk : 0 < k := sub_pos.mpr ((one_lt_div hp).mpr lt)
  have xp := zero_lt_one.trans_le hx
  let g x := (max 1 (h x))^p
  have eq (x) (hx : x ∈ T) : g x = (h x)^p := by simp only [g,max_eq_right (range x hx).1]
  have one x : 1 ≤ g x := Real.one_le_rpow (le_max_left ..) hp.le
  have small (t : ℝ) (ht : 1 ≤ t) (tX : t ≤ X^p) :
      CardBound {x ∈ (T : Set _) | g x ≤ t} (H*t^(k+1)) := by
    have tp := zero_lt_one.trans_le ht
    have bound := num (t^p⁻¹) (Real.one_le_rpow ht (by positivity))
      ((Real.rpow_inv_le_iff_of_pos tp.le xp.le hp).mpr tX)
    let U := T.filter fun x ↦ h x ≤ t^p⁻¹
    have sub : {x ∈ (T : Set _) | g x ≤ t} ⊆ (U : Set _) := by
      rintro x ⟨hx,hg⟩
      rw [eq x hx] at hg
      exact Finset.mem_filter.mpr ⟨hx,(Real.le_rpow_inv_iff_of_pos
        (zero_le_one.trans (range x hx).1) tp.le hp).mpr hg⟩
    refine ⟨U.finite_toSet.subset sub,?_⟩
    have card := Set.ncard_le_ncard sub U.finite_toSet
    rw [Set.ncard_coe_finset] at card
    rw [←Real.rpow_mul tp.le,inv_mul_eq_div] at bound
    rw [show k+1 = s/p by unfold k; ring]
    exact (Nat.cast_le.mpr card).trans bound
  have first := heightInitialReal k hk hh g one T (X^p) (Real.one_le_rpow hx hp.le) small T
    (fun x h ↦ ⟨h,by rw [eq x h]; exact Real.rpow_le_rpow (zero_le_one.trans (range x h).1) (range x h).2 hp.le⟩)
  rw [←Real.rpow_mul xp.le,show p*k=s-p by dsimp [k]; field_simp] at first
  exact (Finset.sum_congr rfl (fun x h ↦ congrArg Inv.inv (eq x h).symm)).trans_le first

end DimensionGrowth.SharpBox
