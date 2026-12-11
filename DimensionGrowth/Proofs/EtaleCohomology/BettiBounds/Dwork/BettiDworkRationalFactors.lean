/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkDeltaIdentity
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiArtinHasseLog
import Mathlib.Tactic

/-! Factorization of a characteristic-zero trace L-series into linear
factors is equivalent to equality of the positive power sums. -/
@[expose] public noncomputable section
open Finset PowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {K : Type} [Field K] [CharZero K]

theorem dworkTraceL_derivative (S : ℕ → K) :
    derivative (R:=K) (dworkTraceL S)=dworkTraceL S*PowerSeries.mk (fun n ↦ S (n+1)) := by
  rw [←dworkTraceLog_derivative]
  exact formalExp_derivative _ (dworkTraceLog_constant S)

theorem dworkTraceL_eq_iff (S T : ℕ → K) :
    dworkTraceL S=dworkTraceL T ↔ ∀ n,S (n+1)=T (n+1) := by
  constructor
  · intro h
    have d := congrArg (derivative (R:=K)) h
    rw [dworkTraceL_derivative,dworkTraceL_derivative,h] at d
    have nz : dworkTraceL T≠0 := fun bad ↦ (one_ne_zero : (1:K)≠0) (by simpa [bad] using (dworkTraceL_constant T).symm)
    have e := mul_left_cancel₀ nz d
    intro n
    simpa only [coeff_mk] using congrArg (coeff n) e
  · intro eqn
    apply congrArg (fun A ↦ subst A (exp K))
    ext n
    simp only [dworkTraceLog,coeff_mk]
    cases n with
    | zero => simp
    | succ n => rw [eqn]

theorem dworkTraceL_linearFactor (a : K) :
    dworkTraceL (fun n ↦ -a^n)=1-C a*X := by
  let H := PowerSeries.mk (fun n ↦ -a^(n+1))
  apply eq_of_logDerivative _ _ H
  · simp [dworkTraceL_constant]
  · exact dworkTraceL_derivative _
  · rw [map_sub,derivative_one,Derivation.leibniz,derivative_C,derivative_X,sub_mul,one_mul,mul_assoc]
    simp only [smul_eq_mul,mul_one,mul_zero,add_zero,zero_sub]
    ext n
    cases n with
    | zero => simp [H]
    | succ n => simp [H,pow_succ,mul_comm]

private theorem dworkTraceL_zero : dworkTraceL (0 : ℕ → K)=1 := by
  apply ((dworkTraceL_eq_iff (0 : ℕ → K) (fun n ↦ -(0:K)^n)).mpr (by simp)).trans
  simpa using dworkTraceL_linearFactor (0:K)

def dworkRootFactors {I : Type} [Fintype I] (a : I → K) : PowerSeries K := ∏ i,(1-C (a i)*X)

private theorem productTrace {I : Type} (s : Finset I) (a : I → K) :
    dworkTraceL (∑ i∈s,fun n : ℕ ↦ -(a i)^n)=∏ i∈s,(1-C (a i)*X) := by
  induction s using Finset.induction_on with
  | empty => simp [dworkTraceL_zero]
  | insert i s h ih => rw [sum_insert h,prod_insert h,dworkTraceL_add,dworkTraceL_linearFactor,ih]

theorem dworkTraceL_rational_iff {I J : Type} [Fintype I] [Fintype J] (S : ℕ → K)
    (a : I → K) (b : J → K) :
    dworkTraceL S*dworkRootFactors b=dworkRootFactors a ↔
      ∀ n,S (n+1)=(∑ i,b i^(n+1))-(∑ i,a i^(n+1)) := by
  unfold dworkRootFactors
  rw [←productTrace,←productTrace,←dworkTraceL_add,dworkTraceL_eq_iff]
  simp only [Pi.add_apply,Finset.sum_apply,Finset.sum_neg_distrib]
  constructor <;> intro h n <;> have e := h n <;> linear_combination e

end DimensionGrowth.BettiPhaseGraph
