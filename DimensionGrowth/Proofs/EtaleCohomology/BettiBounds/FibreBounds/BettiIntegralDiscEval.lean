/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Evaluation of bounded-coefficient series in the open unit disc.
The integral coefficient ring can be any ring mapping into the closed unit ball. -/
@[expose] public noncomputable section
open PowerSeries Finset
namespace DimensionGrowth.BettiPhaseGraph

variable {R K : Type} [CommRing R] [NormedField K] [CompleteSpace K]
variable (h : R →+* K) (bounded : ∀ r,‖h r‖≤1) (x : K) (small : ‖x‖<1)

include bounded small in
omit [CompleteSpace K] in
private theorem discSummable (A : PowerSeries R) : Summable (fun n ↦ ‖h (coeff n A)*x^n‖) := by
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) _ (summable_geometric_of_lt_one (norm_nonneg _) small)
  intro n
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_left (by positivity) (bounded _)

def integralDiscEval : PowerSeries R →+* K where
  toFun A := ∑' n : ℕ,h (coeff n A)*x^n
  map_zero' := by simp
  map_one' := by simp [coeff_one,ite_mul,apply_ite h]
  map_add' A B := by
    simp only [map_add,add_mul]
    exact (discSummable h bounded x small A).of_norm.tsum_add (discSummable h bounded x small B).of_norm
  map_mul' A B := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (discSummable h bounded x small A) (discSummable h bounded x small B)]
    apply tsum_congr
    intro n
    rw [coeff_mul,map_sum,sum_mul]
    apply sum_congr rfl
    intro v hv
    rw [map_mul,←mem_antidiagonal.mp hv,pow_add]
    ring

@[simp] theorem integralDiscEval_apply (A : PowerSeries R) :
    integralDiscEval h bounded x small A=∑' n : ℕ,h (coeff n A)*x^n := rfl

end DimensionGrowth.BettiPhaseGraph
