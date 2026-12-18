/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.PatchLinear
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest


end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.sharpPatchPlanes : Prop :=
  ∀ {k : Type} [Field k] [Infinite k] {n : ℕ} {ι : Type} {U : Ultrafilter ι} {g : ι → Vec k n},
    3 ≤ n → spread U g → ∀ (e : ℕ) (P : ι → Poly k n), (∀ᶠ i in U, (P i).totalDegree ≤ e) →
      compatible U g P → ∃ G : Poly k n, G.totalDegree ≤ e ∧ ∀ᶠ i in U, onOne (g i) G (P i)

theorem Result.sharpPatchPlanes : Claim.sharpPatchPlanes := by
  intro k _ _ n ι U g hn esc e
  induction e with
  | zero =>
    intro P size same
    obtain ⟨i,deg,matchP⟩ := (size.and same).exists
    refine ⟨P i,deg,?_⟩
    filter_upwards [size,matchP] with j dj onP
    have origin := onP 0 (dotProduct_zero _) (dotProduct_zero _)
    have ei := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero deg)
    have ej := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero dj)
    intro x _
    rw [ei,ej,eval_C,eval_C] at origin ⊢
    exact origin
  | succ e ih =>
    intro P size same
    obtain ⟨i,ne,deg,matchP⟩ := ((esc.nonzero (by omega)).and (size.and same)).exists
    let ok (j : ι) (R : Poly k n) := R.totalDegree ≤ e ∧
      ∀ x, g j ⬝ᵥ x = 0 → eval x (P j) - eval x (P i) = g i ⬝ᵥ x * eval x R
    have existsQ : ∀ᶠ j in U, ∃ R, ok j R := by
      filter_upwards [size,matchP,esc (k ∙ g i) (properRank (by rw [finrank_span_singleton ne];omega))]
        with j dj onP out
      exact pairDivide ne out deg dj onP
    let Q (j) := if h : ∃ R, ok j R then h.choose else 0
    have good : ∀ᶠ j in U, ok j (Q j) := by
      filter_upwards [existsQ] with j hj
      rw [show Q j = hj.choose from dite_eq_left hj]
      exact hj.choose_spec
    have comp : compatible U g Q := by
      filter_upwards [good,same,esc.third hn ne] with j hj agrees sep
      filter_upwards [good,agrees,sep] with r hr pair out
      exact pairCancel out hj.2 hr.2 pair
    obtain ⟨R,dr,patch⟩ := ih Q (good.mono fun _ h ↦ h.1) comp
    refine ⟨P i + linForm (g i) * R,(totalDegree_add ..).trans (max_le deg
      ((totalDegree_mul ..).trans (by rw [linDeg ne]; omega))),?_⟩
    filter_upwards [good,patch] with j hj hit
    intro x hx
    rw [map_add,map_mul,evLin,hit _ hx,←hj.2 x hx,add_sub_cancel]

end DimensionGrowth
