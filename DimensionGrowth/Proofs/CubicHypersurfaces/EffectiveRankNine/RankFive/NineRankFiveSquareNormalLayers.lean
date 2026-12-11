/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveProductLevel

/-! A square radical equation retains at most two original-field planes.
The two inherited endpoint deletions are constant on each plane. -/
public noncomputable section
open Finset
open scoped Classical
namespace DimensionGrowth.NineSquarePlane

theorem layers {k : Type} [Field k] [Fintype k] (odd : ringChar k≠2)
    (T : Vec k 3 → ℂ) (μ u d : k) (C : ℝ) (nn : 0≤C)
    (dead : ∀ t : Vec k 3,t 0≠0 → (t 0)^2≠μ → T t=0)
    (plane : ∀ y : k,y≠0 → y^2=μ → ‖∑ z : Vec k 2,T (Fin.cons y z)‖≤C) :
    ‖∑ t : Vec k 3,if t 0≠0 ∧ (t 0+u≠0 ∧ t 0+d≠0) then T t else 0‖≤2*C := by
  let Y := univ.filter fun y : k ↦ y^2=μ
  have two : Y.card≤2 := by
    have eq : (Y.card:ℤ)=quadraticChar k μ+1 := by
      simpa only [Y,Set.toFinset_ofPred] using quadraticChar_card_sqrts odd μ
    rcases quadraticChar_isQuadratic k μ with h|h|h <;> omega
  let mask (y : k) := y≠0 ∧ (y+u≠0 ∧ y+d≠0)
  let R (y : k) := if mask y then ∑ z : Vec k 2,T (Fin.cons y z) else 0
  have regroup : (∑ t : Vec k 3,if mask (t 0) then T t else 0)=∑ y : k,R y := by
    rw [←(Fin.consEquiv (fun _ : Fin 3 ↦ k)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ ↦ ?_
    change (∑ z : Vec k 2,if mask y then T (Fin.cons y z) else 0)=_
    by_cases keep : mask y <;> simp [R,keep]
  rw [show (∑ t : Vec k 3,if t 0≠0 ∧ (t 0+u≠0 ∧ t 0+d≠0) then T t else 0)=_ from regroup,
    ←sum_subset (subset_univ Y) (fun y _ off ↦ ?_)]
  · calc
      _ ≤ ∑ _ ∈ Y,C := (norm_sum_le ..).trans (sum_le_sum fun y hy ↦ by
        by_cases keep : mask y
        · simpa only [R,ite_eq_left keep] using plane y keep.1 (mem_filter.mp hy).2
        · simpa only [R,ite_eq_right keep,norm_zero] using nn)
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right (by exact_mod_cast two) nn
  by_cases hit : mask y
  · simp only [R,ite_eq_left hit]
    exact sum_eq_zero fun z _ ↦ dead (Fin.cons y z) hit.1 (fun h ↦ off (mem_filter.mpr ⟨mem_univ _,h⟩))
  · exact ite_eq_right hit

end DimensionGrowth.NineSquarePlane
