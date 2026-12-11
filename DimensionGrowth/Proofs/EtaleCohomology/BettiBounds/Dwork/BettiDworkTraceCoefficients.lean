/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkRationalFactors
import Mathlib.Tactic

/-! Coefficients of the trace exponential commute with coefficient embeddings.
The logarithmic derivative gives a complex exponential bound with the same
base as the bound for the positive power traces. -/
@[expose] public noncomputable section
open Finset PowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {E K : Type} [Field E] [Field K] [CharZero E] [CharZero K]

theorem dworkTraceL_map (v : E →+* K) (S : ℕ → E) :
    PowerSeries.map v (dworkTraceL S)=dworkTraceL (fun n ↦ v (S n)) := by
  unfold dworkTraceL
  have log : PowerSeries.map v (dworkTraceLog S)=dworkTraceLog (fun n ↦ v (S n)) := by
    ext n
    simp [dworkTraceLog,map_div₀]
  exact (map_subst (h:=v) (HasSubst.of_constantCoeff_zero' (dworkTraceLog_constant S)) (exp E)).trans
    (by rw [map_exp]; exact congrArg (fun G ↦ subst G (exp K)) log)

theorem dworkTraceL_recurrence (S : ℕ → E) (n : ℕ) :
    coeff (n+1) (dworkTraceL S)*(n+1 : ℕ) =
      ∑ i ∈ range (n+1),coeff i (dworkTraceL S)*S (n-i+1) := by
  have eq := congrArg (coeff n) (dworkTraceL_derivative S)
  simpa only [coeff_derivative,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,coeff_mk,
    Nat.cast_add,Nat.cast_one,mul_comm (↑n+1) _] using eq

theorem dworkTraceL_complex_bound (S : ℕ → ℂ) {C : ℝ} (pos : 0≤C)
    (bound : ∀ n,‖S (n+1)‖≤C^(n+1)) (n : ℕ) : ‖coeff n (dworkTraceL S)‖≤C^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff,dworkTraceL_constant]
    | succ n =>
      have h := norm_sum_le (range (n+1)) (fun i ↦ coeff i (dworkTraceL S)*S (n-i+1))
      rw [←dworkTraceL_recurrence,norm_mul,Complex.norm_natCast] at h
      have step : ∀ i ∈ range (n+1),‖coeff i (dworkTraceL S)*S (n-i+1)‖≤C^(n+1) := by
        intro i hi
        have il := mem_range.mp hi
        rw [norm_mul,show n+1=i+(n-i+1) by omega,pow_add]
        exact mul_le_mul (ih i il) (bound (n-i)) (norm_nonneg _) (pow_nonneg pos _)
      have lim := h.trans (sum_le_sum step)
      simp only [sum_const,card_range,nsmul_eq_mul] at lim
      rw [mul_comm ((n+1:ℕ):ℝ)] at lim
      exact (mul_le_mul_iff_left₀ (by positivity : 0<((n+1:ℕ):ℝ))).mp lim

/-- Agreement of traces through degree N determines that many coefficients. -/
theorem dworkTraceL_coeff_congr (S T : ℕ → E) (N : ℕ) (h : ∀ i<N,S (i+1)=T (i+1)) :
    ∀ n≤N,coeff n (dworkTraceL S)=coeff n (dworkTraceL T) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff,dworkTraceL_constant]
    | succ n =>
      intro le
      apply mul_right_cancel₀ (show ((n+1:ℕ):E)≠0 by exact_mod_cast Nat.succ_ne_zero n)
      rw [dworkTraceL_recurrence,dworkTraceL_recurrence]
      apply sum_congr rfl
      intro i hi
      have il := mem_range.mp hi
      rw [ih i il (by omega),h (n-i) (by omega)]

end DimensionGrowth.BettiPhaseGraph
