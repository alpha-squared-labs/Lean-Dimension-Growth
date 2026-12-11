/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkFiniteTraceLimit
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkFiniteNewton
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Derivative
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiArtinHasseLog
import Mathlib.Tactic

/-! The infinite Fredholm determinant is the exponential of the negative
sum of Frobenius power traces with coefficient 1/m, as in (2.10). -/
@[expose] public noncomputable section
open Finset Filter PowerSeries
open scoped Topology Classical
namespace DimensionGrowth.BettiPhaseGraph

def dworkPowerTrace {J K : Type} [CommSemiring K] [TopologicalSpace K]
    (α : MvPowerSeries J K → MvPowerSeries J K) (n : ℕ) :=
  ∑' w : J →₀ ℕ,MvPowerSeries.coeff w (α^[n] (MvPowerSeries.monomial w 1))

def dworkTraceLog {K : Type} [Field K] (S : ℕ → K) : PowerSeries K :=
  mk fun n ↦ S n/(n:K)

theorem dworkTraceLog_constant {K : Type} [Field K] (S : ℕ → K) : constantCoeff (dworkTraceLog S)=0 := by
  simp [←coeff_zero_eq_constantCoeff_apply,dworkTraceLog]

theorem dworkTraceLog_derivative {K : Type} [Field K] [CharZero K] (S : ℕ → K) :
    derivative (R:=K) (dworkTraceLog S)=mk (fun n ↦ S (n+1)) := by
  ext n
  have nz : (n:K)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
  simp [coeff_derivative,dworkTraceLog,nz]

variable {J K : Type} [Fintype J] [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable [IsAlgClosed K]

theorem dworkFredholm_newton {q : ℕ} (hq : 1<q) {G : MvPowerSeries J K} {ρ : ℝ}
    (pos : 0<ρ) (small : ρ<1) (bound : DworkCoefficientBound ρ G) (n : ℕ) :
    dworkPowerTrace (dworkFrobenius q G) (n+1)= -((n+1:ℕ):K)*dworkFredholmCoeff q G (n+1)-
      ∑ i : Fin n,dworkFredholmCoeff q G (n-i.val)*dworkPowerTrace (dworkFrobenius q G) (i.val+1) := by
  have c := dworkFredholmCoeff_finiteDet hq pos small bound
  have t := dworkFiniteTrace_limit hq pos small bound
  apply tendsto_nhds_unique (t n)
  apply Tendsto.congr (fun T ↦ (dworkFiniteMatrix_newton (dworkFiniteMatrix q G T) n).symm)
  exact ((c (n+1)).const_mul _).sub (tendsto_finsetSum univ (fun i _ ↦ (c (n-i.val)).mul (t i.val)))

omit [IsAlgClosed K] in
theorem dworkFredholm_constant {q : ℕ} (hq : 1<q) {G : MvPowerSeries J K} {ρ : ℝ}
    (pos : 0<ρ) (small : ρ<1) (bound : DworkCoefficientBound ρ G) : dworkFredholmCoeff q G 0=1 := by
  refine tendsto_nhds_unique (dworkFredholmCoeff_finiteDet hq pos small bound 0) ?_
  convert (tendsto_const_nhds : Tendsto (fun _ : Finset (J →₀ ℕ) ↦ (1:K)) atTop (𝓝 1)) using 1
  funext T
  simpa only [Polynomial.coeff_zero_eq_eval_zero] using (dworkFiniteMatrix q G T).eval_charpolyRev

theorem dworkFredholm_trace_exponential [CharZero K] {q : ℕ} (hq : 1<q) {G : MvPowerSeries J K} {ρ : ℝ}
    (pos : 0<ρ) (small : ρ<1) (bound : DworkCoefficientBound ρ G) :
    mk (dworkFredholmCoeff q G)=subst (dworkTraceLog (-dworkPowerTrace (dworkFrobenius q G))) (exp K) := by
  let F := mk (dworkFredholmCoeff q G)
  let S := dworkPowerTrace (dworkFrobenius q G)
  let L := dworkTraceLog (-S)
  have z : constantCoeff L=0 := dworkTraceLog_constant _
  apply eq_of_logDerivative F (formalExp L) (derivative (R:=K) L)
  · rw [formalExp_constant _ z,←coeff_zero_eq_constantCoeff_apply,coeff_mk]
    exact dworkFredholm_constant hq pos small bound
  · ext n
    rw [coeff_derivative,show derivative (R:=K) L=mk (fun n ↦ -S (n+1)) from dworkTraceLog_derivative _,
      mul_comm F,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ]
    simp only [F,coeff_mk,Nat.sub_self,dworkFredholm_constant hq pos small bound,mul_one]
    have h := dworkFredholm_newton hq pos small bound n
    change S (n+1)=_ at h
    rw [←Fin.sum_univ_eq_sum_range]
    simp only [neg_mul,Finset.sum_neg_distrib]
    have comm : (∑ i : Fin n,S (i.val+1)*dworkFredholmCoeff q G (n-i.val))=
        ∑ i : Fin n,dworkFredholmCoeff q G (n-i.val)*S (i.val+1) := by apply sum_congr rfl; intro i _; ring
    rw [comm]
    push_cast at h
    dsimp only [S] at *
    linear_combination h
  · exact formalExp_derivative L z

end DimensionGrowth.BettiPhaseGraph
