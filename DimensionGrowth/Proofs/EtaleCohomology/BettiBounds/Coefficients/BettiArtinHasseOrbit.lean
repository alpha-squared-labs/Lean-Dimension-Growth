/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiArtinHasseParameter
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiArtinHasseLog
import Mathlib.Tactic

/-! For a finite Frobenius orbit the logarithm of the product of
Artin–Hasse factors is the orbit sum times the one-variable logarithm. -/
@[expose] public noncomputable section
open Finset PowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

variable {I K : Type} [Fintype I] [Field K] [CharZero K]

omit [CharZero K] in
private theorem orbitSum_pow (p : ℕ) (u : I → K) (σ : Equiv.Perm I)
    (cyc : ∀ i,u (σ i)=u i^p) (j : ℕ) : ∑ i,u i^(p^j)=∑ i,u i := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ = ∑ i,u (σ i)^(p^j) := by simp only [cyc,←pow_mul,pow_succ']
      _ = _ := (Equiv.sum_comp σ (fun i ↦ u i^(p^j))).trans ih

theorem artinHasseLog_orbit (p : ℕ) [Fact p.Prime] (h : ℚ_[p] →+* K)
    (u : I → K) (σ : Equiv.Perm I) (cyc : ∀ i,u (σ i)=u i^p) :
    ∑ i,rescale (u i) ((artinHasseLog p).map h) =
      C (∑ i,u i)*((artinHasseLog p).map h) := by
  ext n
  rw [map_sum,coeff_C_mul,Finset.sum_congr rfl (fun i _ ↦ coeff_rescale _ _ _),←sum_mul]
  by_cases hit : ∃ j : ℕ,p^j=n
  · obtain ⟨j,rfl⟩ := hit
    rw [orbitSum_pow p u σ cyc]
  · simp [artinHasseLog,hit]

omit [Fintype I] in
private theorem formalExp_prod {s : Finset I} (A : I → PowerSeries K)
    (z : ∀ i,constantCoeff (A i)=0) :
    ∏ i ∈ s,formalExp (A i)=formalExp (∑ i ∈ s,A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (formalExp_nsmul (0 : PowerSeries K) (by simp) 0).symm
  | insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,ih,formalExp_add _ _ (z i) (by simp [z])]

/-- Formal orbit product in characteristic zero, before choosing the splitting parameter. -/
theorem artinHasseSeries_orbit (p : ℕ) [Fact p.Prime] (h : ℚ_[p] →+* K)
    (u : I → K) (σ : Equiv.Perm I) (cyc : ∀ i,u (σ i)=u i^p) :
    ∏ i,rescale (u i) ((artinHasseSeries p).map h) =
      subst (C (∑ i,u i)*((artinHasseLog p).map h)) (exp K) := by
  let L := (artinHasseLog p).map h
  have z : constantCoeff L=0 := by
    rw [←coeff_zero_eq_constantCoeff_apply,show L=(artinHasseLog p).map h from rfl,coeff_map,
      coeff_zero_eq_constantCoeff,artinHasseLog_constant,map_zero]
  have eqn : (artinHasseSeries p).map h=formalExp L := by
    unfold artinHasseSeries formalExp
    have hm := map_subst (h:=h) (HasSubst.of_constantCoeff_zero' (artinHasseLog_constant p)) (exp ℚ_[p])
    exact hm.trans (congrArg (subst L) (map_exp h))
  have factor (i : I) : rescale (u i) (formalExp L)=formalExp (rescale (u i) L) := by
    simp only [formalExp,rescale_eq_subst]
    exact subst_comp_subst_apply (R:=K) (S:=K) (T:=K) (HasSubst.of_constantCoeff_zero' z)
      (HasSubst.smul_X' (u i)) (exp K)
  simp_rw [eqn,factor]
  have z' (i : I) : constantCoeff (rescale (u i) L)=0 := by
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_rescale,coeff_zero_eq_constantCoeff,z,mul_zero]
  rw [formalExp_prod _ z']
  exact congrArg (fun B ↦ subst B (exp K)) (artinHasseLog_orbit p h u σ cyc)

end DimensionGrowth.BettiPhaseGraph
