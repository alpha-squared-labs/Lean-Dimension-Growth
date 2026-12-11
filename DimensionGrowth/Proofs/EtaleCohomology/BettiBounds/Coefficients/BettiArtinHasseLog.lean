/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

/-! The p-typical logarithm and the Frobenius equation of the actual
Artin–Hasse series exp(sum X^(p^j)/p^j) in characteristic zero. -/
@[expose] public noncomputable section
open Finset PowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

def artinHasseLog (p : ℕ) [Fact p.Prime] : PowerSeries ℚ_[p] :=
  mk fun n ↦ if ∃ j : ℕ,p^j=n then (n:ℚ_[p])⁻¹ else 0

theorem artinHasseLog_constant (p : ℕ) [Fact p.Prime] : constantCoeff (artinHasseLog p)=0 := by
  simp [artinHasseLog,←coeff_zero_eq_constantCoeff_apply]

theorem artinHasseLog_expand (p : ℕ) [Fact p.Prime] :
    C (p:ℚ_[p])*artinHasseLog p=expand p (Fact.out : p.Prime).ne_zero (artinHasseLog p)+C (p:ℚ_[p])*X := by
  let hp := (Fact.out : p.Prime)
  ext n
  rw [coeff_C_mul,map_add,coeff_expand,coeff_C_mul,coeff_X]
  by_cases hit : n=1
  · subst n
    have bad : ¬p∣1 := Nat.Prime.not_dvd_one hp
    simp [artinHasseLog,bad]
  rw [ite_eq_right hit,mul_zero,add_zero]
  by_cases divides : p∣n
  · obtain ⟨m,rfl⟩ := divides
    rw [ite_eq_left (dvd_mul_right p m),Nat.mul_div_cancel_left _ hp.pos]
    have power : (∃ j : ℕ,p^j=p*m) ↔ ∃ j : ℕ,p^j=m := by
      constructor
      · rintro ⟨j,hj⟩
        cases j with
        | zero => exact (hit (hj.symm.trans (pow_zero p))).elim
        | succ j => exact ⟨j,Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [pow_succ',Nat.mul_comm] using hj)⟩
      · rintro ⟨j,rfl⟩; exact ⟨j+1,pow_succ' _ _⟩
    simp only [artinHasseLog,coeff_mk,power]
    split_ifs
    · push_cast
      rw [mul_inv_rev]
      have nz : (p:ℚ_[p])≠0 := by exact_mod_cast hp.ne_zero
      field_simp [nz]
    · simp
  · have noPower : ¬∃ j : ℕ,p^j=n := by
      rintro ⟨j,rfl⟩
      cases j with
      | zero => simp at hit
      | succ j => exact divides (dvd_pow_self p (by omega))
    simp [artinHasseLog,divides,noPower]

variable {K : Type} [Field K] [CharZero K]

private theorem eq_of_logDerivative (F G H : PowerSeries K) (f0 : constantCoeff F=constantCoeff G)
    (df : derivative (R:=K) F=F*H) (dg : derivative (R:=K) G=G*H) : F=G := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using f0
    | succ n =>
      have h : coeff n (F*H)=coeff n (G*H) := by
        simp only [coeff_mul]
        apply sum_congr rfl
        intro x hx
        have e := mem_antidiagonal.mp hx
        rw [ih x.1 (by omega)]
      rw [←df,←dg,coeff_derivative,coeff_derivative] at h
      exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n) h

private def formalExp (A : PowerSeries K) : PowerSeries K := subst A (exp K)

private theorem formalExp_derivative (A : PowerSeries K) (z : constantCoeff A=0) :
    derivative (R:=K) (formalExp A)=formalExp A*derivative (R:=K) A := by
  rw [formalExp,derivative_subst (HasSubst.of_constantCoeff_zero' z),derivative_exp]

private theorem formalExp_constant (A : PowerSeries K) (z : constantCoeff A=0) : constantCoeff (formalExp A)=1 := by
  rw [formalExp,constantCoeff_eq]
  simpa using constantCoeff_subst_of_constantCoeff_zero (a:=A) z (exp K)

private theorem formalExp_add (A B : PowerSeries K) (a : constantCoeff A=0) (b : constantCoeff B=0) :
    formalExp (A+B)=formalExp A*formalExp B := by
  apply eq_of_logDerivative _ _ (derivative (R:=K) (A+B))
  · simp [formalExp_constant,a,b]
  · exact formalExp_derivative _ (by simp [a,b])
  · rw [Derivation.leibniz,map_add,formalExp_derivative _ a,formalExp_derivative _ b]
    simp only [smul_eq_mul]
    ring

private theorem formalExp_nsmul (A : PowerSeries K) (z : constantCoeff A=0) (n : ℕ) :
    formalExp (n • A)=formalExp A^n := by
  induction n with
  | zero =>
    simp only [zero_smul,pow_zero]
    apply eq_of_logDerivative _ _ 0
    · rw [formalExp_constant _ (by simp)]; simp
    · rw [formalExp_derivative _ (by simp),map_zero]
    · simp
  | succ n ih =>
    rw [succ_nsmul,formalExp_add _ _ (by simp [z]) z,ih,pow_succ]

def artinHasseSeries (p : ℕ) [Fact p.Prime] : PowerSeries ℚ_[p] := subst (artinHasseLog p) (exp ℚ_[p])

theorem artinHasseSeries_constant (p : ℕ) [Fact p.Prime] : constantCoeff (artinHasseSeries p)=1 :=
  formalExp_constant _ (artinHasseLog_constant p)

theorem artinHasseSeries_linear (p : ℕ) [Fact p.Prime] : coeff 1 (artinHasseSeries p)=1 := by
  let L := artinHasseLog p
  have z := artinHasseLog_constant p
  have e := congrArg (coeff 0) (formalExp_derivative L z)
  rw [coeff_derivative,coeff_zero_eq_constantCoeff,map_mul,formalExp_constant _ z,one_mul,
    ←coeff_zero_eq_constantCoeff_apply,coeff_derivative] at e
  simpa [artinHasseSeries,formalExp,L,artinHasseLog] using e

theorem artinHasseSeries_frobenius (p : ℕ) [Fact p.Prime] :
    (artinHasseSeries p)^p=expand p (Fact.out : p.Prime).ne_zero (artinHasseSeries p)*rescale (p:ℚ_[p]) (exp ℚ_[p]) := by
  let hp := (Fact.out : p.Prime)
  have z := artinHasseLog_constant p
  change formalExp (artinHasseLog p)^p=_
  rw [←formalExp_nsmul _ z,nsmul_eq_mul,←map_natCast (C : ℚ_[p] →+* PowerSeries ℚ_[p]),artinHasseLog_expand,
    formalExp_add _ _ (by simpa using z) (by simp)]
  congr 1
  · change formalExp (expand p hp.ne_zero (artinHasseLog p))=expand p hp.ne_zero (formalExp (artinHasseLog p))
    simp only [expand_apply,formalExp]
    exact (subst_comp_subst_apply (R:=ℚ_[p]) (S:=ℚ_[p]) (T:=ℚ_[p])
      (a:=artinHasseLog p) (b:=(X:PowerSeries ℚ_[p])^p)
      (HasSubst.of_constantCoeff_zero' z) (.X_pow hp.ne_zero) (exp ℚ_[p])).symm
  · rw [rescale_eq_subst,smul_eq_C_mul]
    rfl

end DimensionGrowth.BettiPhaseGraph
