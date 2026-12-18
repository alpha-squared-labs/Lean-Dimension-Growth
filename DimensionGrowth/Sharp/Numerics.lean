/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The numerical steps at the two endpoints. The induction takes a real
height, and all quartic inequalities hold for every real r ≥ 6. -/
@[expose] public noncomputable section
namespace DimensionGrowth

def Claim.sharpHeightInduction : Prop :=
  ∀ (M : ℝ → ℝ) (T A C t : ℝ), 2 ≤ T → 0 ≤ t → t < 1 →
    (∀ B, 1 ≤ B → B ≤ T → M B ≤ A) →
    (∀ B, T < B → M B ≤ max A (C + t*M (B/2))) →
    ∀ B ≥ (1:ℝ), M B ≤ max A (C/(1-t))

theorem Result.sharpHeightInduction : Claim.sharpHeightInduction := by
  intro M T A C t hT ht lt base step B hb
  let L := max A (C/(1-t))
  have lo : A ≤ L := le_max_left ..
  have cost : C ≤ L*(1-t) := (div_le_iff₀ (by linarith)).mp (le_max_right ..)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt B (by norm_num : (1:ℝ)<2)
  induction m generalizing B with
  | zero => rw [pow_zero] at hm; linarith
  | succ m ih =>
    by_cases small : B ≤ T
    · exact (base B hb small).trans lo
    have past := lt_of_not_ge small
    have recBd : M (B/2) ≤ L := by
      exact ih _ (by linarith) (by rw [pow_succ] at hm; linarith)
    exact (step B past).trans (max_le lo
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_left recBd ht)).trans (by linarith)))

def Claim.quarticExponents : Prop :=
  ∀ r : ℝ, 6 ≤ r →
    let α := 1-1/r
    let τ := 1/r-3/r^3
    let q := (r-2)/r-τ
    let d := r-1
    let cost (a b c : ℝ) := a+(r+1-b)*q-c*α
    0 < τ ∧ 0 < q ∧ q < 1 ∧ τ*(r+2/r) < 1 ∧ 2+(d-3/2)*α < d ∧
    cost 0 0 0 < d ∧ cost 1 (1/4) 0 < d ∧ cost (3/2) (1/2) 0 < d ∧
    cost (17/12) (5/12) 0 < d ∧ cost (11/8) (3/8) 0 < d ∧
    cost (53/32) (85/128) 0 < d ∧ cost 2 0 1 < d ∧ cost 2 (1/2) (1/2) < d

set_option maxHeartbeats 1000000 in
theorem Result.quarticExponents : Claim.quarticExponents := by
  intro r hr
  obtain ⟨z,hz,rfl⟩ := le_iff_exists_nonneg_add.mp hr
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply sub_pos.mp
    field_simp
    ring_nf
    positivity

def Claim.sharpNeighbourBudget : Prop :=
  ∀ (n c : ℕ) (B ρ η t : ℝ), 1 ≤ B → 0 < η → η < ρ → c*ρ < t →
    let R := B^(1-ρ)
    B^((n:ℝ)-2-t)*(B/R)^c ≤ B^((n:ℝ)-2) ∧
      ∀ (j : ℕ), 1 ≤ j → ∀ J > (0:ℝ),
        R^j/J * (J*B^((n:ℝ)-j-2+η)) * (B/R)^(j-1) ≤ B^((n:ℝ)-2)

theorem Result.sharpNeighbourBudget : Claim.sharpNeighbourBudget := by
  intro n c B ρ η t hb _ slack gain R
  have bp := zero_lt_one.trans_le hb
  have ratio : B/R = B^ρ := by
    dsimp only [R]
    rw [Real.rpow_sub bp,Real.rpow_one]
    field_simp
  rw [ratio]
  constructor
  · rw [←Real.rpow_mul_natCast bp.le,←Real.rpow_add bp]
    exact Real.rpow_le_rpow_of_exponent_le hb (by linarith)
  · intro j hj J hjp
    rw [div_mul_eq_mul_div,←mul_assoc, mul_comm (R^j),mul_assoc, mul_div_cancel_left₀ _ hjp.ne']
    dsimp only [R]
    rw [←Real.rpow_mul_natCast bp.le,←Real.rpow_mul_natCast bp.le,
      ←Real.rpow_add bp,←Real.rpow_add bp,Nat.cast_sub hj,Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le hb (by linarith)

end DimensionGrowth
