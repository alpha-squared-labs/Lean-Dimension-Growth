/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkFredholmIdentity
public import Mathlib.RingTheory.PowerSeries.Inverse
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiArtinHasseLog
import Mathlib.Tactic

/-! The finite difference on Fredholm determinants, including the
torus factor and the parity in Adolphson–Sperber (2.11). -/
@[expose] public noncomputable section
open PowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {K : Type} [Field K] [CharZero K]

def dworkTraceL (S : ℕ → K) : PowerSeries K := subst (dworkTraceLog S) (exp K)

def dworkDelta (q : K) (F : PowerSeries K) := F*(rescale q F)⁻¹

theorem dworkTraceL_constant (S : ℕ → K) : constantCoeff (dworkTraceL S)=1 :=
  formalExp_constant _ (dworkTraceLog_constant S)

theorem dworkTraceL_add (A B : ℕ → K) : dworkTraceL (A+B)=dworkTraceL A*dworkTraceL B := by
  have h : dworkTraceLog (A+B)=dworkTraceLog A+dworkTraceLog B := by ext n; simp [dworkTraceLog,add_div]
  unfold dworkTraceL
  rw [h]
  exact formalExp_add _ _ (dworkTraceLog_constant _) (dworkTraceLog_constant _)

theorem dworkTraceL_rescale (q : K) (S : ℕ → K) :
    rescale q (dworkTraceL S)=dworkTraceL (fun n ↦ q^n*S n) := by
  have h : rescale q (dworkTraceLog S)=dworkTraceLog (fun n ↦ q^n*S n) := by
    ext n
    simp [coeff_rescale,dworkTraceLog,mul_div_assoc]
  unfold dworkTraceL
  rw [←h]
  simp only [rescale_eq_subst]
  exact subst_comp_subst_apply (R:=K) (S:=K) (T:=K) (HasSubst.of_constantCoeff_zero' (dworkTraceLog_constant S))
    (HasSubst.smul_X' q) (exp K)

theorem dworkDelta_traceL (q : K) (S : ℕ → K) :
    dworkDelta q (dworkTraceL S)=dworkTraceL (fun n ↦ (1-q^n)*S n) := by
  unfold dworkDelta
  rw [dworkTraceL_rescale]
  symm
  apply (eq_mul_inv_iff_mul_eq (by rw [dworkTraceL_constant]; exact one_ne_zero)).mpr
  rw [←dworkTraceL_add]
  congr 1
  funext n
  simp only [Pi.add_apply]
  ring

theorem dworkDelta_iterate (q : K) (S : ℕ → K) (d : ℕ) :
    (dworkDelta q)^[d] (dworkTraceL S)=dworkTraceL (fun n ↦ (1-q^n)^d*S n) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply',ih,dworkDelta_traceL]
    congr 1
    funext n
    ring

variable {J E : Type} [Fintype J] [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
variable [CharZero E] [IsAlgClosed E]

theorem dworkFredholm_delta {q : ℕ} (hq : 1<q) {G : MvPowerSeries J E} {ρ : ℝ}
    (pos : 0<ρ) (small : ρ<1) (bound : DworkCoefficientBound ρ G) (d : ℕ) :
    (dworkDelta (q:E))^[d] (mk (dworkFredholmCoeff q G))=dworkTraceL (fun n ↦
      let S := ((q:E)^n-1)^d*dworkPowerTrace (dworkFrobenius q G) n
      if Even d then -S else S) := by
  rw [dworkFredholm_trace_exponential hq pos small bound]
  change (dworkDelta (q:E))^[d] (dworkTraceL _)=_
  rw [dworkDelta_iterate]
  congr 1
  funext n
  simp only [Pi.neg_apply]
  rw [show 1-(q:E)^n= -((q:E)^n-1) by ring]
  by_cases h : Even d
  · rw [h.neg_pow,ite_eq_left h,mul_neg]
  · rw [(Nat.not_even_iff_odd.mp h).neg_pow,ite_eq_right h,neg_mul_neg]

end DimensionGrowth.BettiPhaseGraph
