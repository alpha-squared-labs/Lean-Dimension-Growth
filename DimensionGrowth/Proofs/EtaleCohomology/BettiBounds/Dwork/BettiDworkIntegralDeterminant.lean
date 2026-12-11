/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkTraceCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkFiniteTraceModel
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiArtinHasseLog
import Mathlib.Tactic

/-! The two signs of the normalized trace exponential have coefficients in
the original character ring. Each coefficient is realized by the reverse
characteristic polynomial of a finite trace model or by its unit inverse. -/
@[expose] public noncomputable section
open Finset PowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {I R K : Type} [Fintype I] [DecidableEq I] [CommRing R] [Field K] [CharZero K] [IsAlgClosed K]

theorem dworkMatrix_negativeL (M : Matrix I I K) :
    dworkTraceL (fun n ↦ -(M^n).trace)=(M.charpolyRev : PowerSeries K) := by
  let S (n : ℕ) := (M^n).trace
  let F : PowerSeries K := M.charpolyRev
  let L := dworkTraceLog (-S)
  have z : constantCoeff L=0 := dworkTraceLog_constant _
  have c : M.charpolyRev.coeff 0=1 := by rw [Polynomial.coeff_zero_eq_eval_zero,M.eval_charpolyRev]
  symm
  apply eq_of_logDerivative F (formalExp L) (derivative (R:=K) L)
  · rw [formalExp_constant _ z,←coeff_zero_eq_constantCoeff_apply]; simpa only [F,Polynomial.coeff_coe] using c
  · ext n
    rw [coeff_derivative,show derivative (R:=K) L=mk (fun n ↦ -S (n+1)) from dworkTraceLog_derivative _,
      mul_comm F,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ]
    simp only [F,coeff_mk,Polynomial.coeff_coe,Nat.sub_self,c,mul_one]
    have h := dworkFiniteMatrix_newton M n
    rw [←Fin.sum_univ_eq_sum_range]
    simp only [neg_mul,Finset.sum_neg_distrib]
    have comm : (∑ i : Fin n,S (i.val+1)*M.charpolyRev.coeff (n-i.val))=
        ∑ i : Fin n,M.charpolyRev.coeff (n-i.val)*S (i.val+1) := by apply sum_congr rfl; intro i _; ring
    rw [comm]
    push_cast at h
    dsimp only [S] at *
    linear_combination h
  · exact formalExp_derivative L z

omit [IsAlgClosed K] [CharZero K] in
theorem dworkMatrix_charpolyRev_map (v : R →+* K) (M : Matrix I I R) :
    M.charpolyRev.map v=(M.map v).charpolyRev := by
  unfold Matrix.charpolyRev
  rw [←Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases eq : i=j <;> simp [Matrix.one_apply,eq]

theorem dworkMatrix_signedL_lift (v : R →+* K) (M : Matrix I I R) (neg : Bool) :
    ∃ B : PowerSeries R, PowerSeries.map v B =
      dworkTraceL (fun n ↦ if neg then -v (M^n).trace else v (M^n).trace) := by
  let A := M.map v
  let Q : PowerSeries R := M.charpolyRev
  have tr (n : ℕ) : v (M^n).trace=(A^n).trace := by
    change v (∑ i,(M^n) i i)=_
    rw [map_sum]
    have h : (v.mapMatrix (M^n))=(A^n) := map_pow v.mapMatrix M n
    exact congrArg Matrix.trace h
  have mapped : PowerSeries.map v Q = dworkTraceL (fun n ↦ -v (M^n).trace) := by
    simp_rw [tr]
    rw [dworkMatrix_negativeL,←dworkMatrix_charpolyRev_map]
    ext n; simp [Q]
  cases neg with
  | true => exact ⟨Q,by simpa using mapped⟩
  | false =>
    have c : constantCoeff Q=1 := by
      rw [←coeff_zero_eq_constantCoeff_apply]; simpa only [Q,Polynomial.coeff_coe,Polynomial.coeff_zero_eq_eval_zero] using M.eval_charpolyRev
    have inv := congrArg (PowerSeries.map v) (PowerSeries.mul_invOfUnit Q 1 c)
    simp only [map_mul,map_one] at inv
    let T := fun n ↦ v (M^n).trace
    have one : dworkTraceL (-T+T)=1 := by
      rw [neg_add_cancel]
      apply ((dworkTraceL_eq_iff _ (fun n ↦ -(0:K)^n)).mpr (by simp)).trans
      simpa using dworkTraceL_linearFactor (0:K)
    rw [dworkTraceL_add] at one
    have nz : PowerSeries.map v Q≠0 := by intro z; simp [z] at inv
    refine ⟨Q.invOfUnit 1,?_⟩
    apply mul_left_cancel₀ nz
    apply inv.trans
    rw [mapped]
    change 1=dworkTraceL (-T)*dworkTraceL T
    exact one.symm

theorem dworkExtension_signedL_coeff {k J : Type} [Field k] [Fintype k] [Fintype J]
    (χ : AddChar k R) (f : MvPolynomial J k) (v : R →+* K) (neg : Bool) (n : ℕ) :
    ∃ b : R,v b=coeff n (dworkTraceL (fun m ↦
      if neg then -v (dworkExtensionSum χ f m) else v (dworkExtensionSum χ f m))) := by
  obtain ⟨I,ft,de,M,t⟩ := dworkFiniteTraceModel χ f n
  letI := ft
  letI := de
  obtain ⟨B,eq⟩ := dworkMatrix_signedL_lift v M neg
  refine ⟨coeff n B,?_⟩
  rw [←coeff_map,eq]
  exact dworkTraceL_coeff_congr _ _ n (fun i hi ↦ by rw [t i hi]) n le_rfl

end DimensionGrowth.BettiPhaseGraph
