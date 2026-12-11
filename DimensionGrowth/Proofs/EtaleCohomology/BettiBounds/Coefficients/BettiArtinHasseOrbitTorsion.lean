/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiFormalOrbitDivisibility
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiIntegralDiscEval
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Tactic

/-! At an Artin–Hasse splitting parameter the product on a finite integral
Frobenius orbit is itself a p-th root of unity. Divisibility is first proved
over the valuation ring, so evaluation takes place on the full open disc. -/
@[expose] public noncomputable section
open PowerSeries Finset
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

theorem artinHasseValue_orbit_pow {I : Type} [Fintype I] (p : ℕ) [Fact p.Prime]
    (u : I → PadicComplex p) (unit : ∀ i,‖u i‖≤1) (σ : Equiv.Perm I) (cyc : ∀ i,u (σ i)=u i^p)
    (γ : PadicComplex p) (small : ‖γ‖<1) (m : ℕ) (root : artinHasseValue p γ^m=1) :
    (∏ i,artinHasseValue p (γ*u i))^m=1 := by
  let O := (NormedField.valuation (K:=PadicComplex p)).integer
  let h : O →+* PadicComplex p := O.subtype
  have bounded (r : O) : ‖h r‖≤1 := r.property
  let E : PowerSeries O := mk (fun n ↦ ⟨artinHasseCoefficient p n,artinHasseCoefficient_bound p n⟩)
  let a (i : I) : O := ⟨u i,unit i⟩
  let W : PowerSeries O := ∏ i,rescale (a i) E
  let j := algebraMap ℚ_[p] (PadicComplex p)
  let L := (artinHasseLog p).map j
  have e0 : constantCoeff E=1 := by
    apply Subtype.ext
    rw [←coeff_zero_eq_constantCoeff_apply]
    simp only [E,coeff_mk]
    change artinHasseCoefficient p 0=1
    simp [artinHasseCoefficient,coeff_zero_eq_constantCoeff,artinHasseSeries_constant]
  have e1 : IsUnit (coeff 1 (E-1)) := by
    have one : coeff 1 E=1 := by
      apply Subtype.ext
      simp only [E,coeff_mk]
      change artinHasseCoefficient p 1=1
      simp [artinHasseCoefficient,artinHasseSeries_linear]
    simp [one,coeff_one]
  have const (i : I) : constantCoeff (rescale (a i) E)=1 := by
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_rescale,coeff_zero_eq_constantCoeff,e0,pow_zero,one_mul]
  have w0 : constantCoeff W=1 := by simp [W,map_prod,const]
  have Em : E.map h=(artinHasseSeries p).map j := by ext n; simp only [coeff_map,E,coeff_mk]; rfl
  have z : constantCoeff L=0 := by
    rw [←coeff_zero_eq_constantCoeff_apply,show L=(artinHasseLog p).map j from rfl,coeff_map,
      coeff_zero_eq_constantCoeff,artinHasseLog_constant,map_zero]
  have e : E.map h=subst L (exp (PadicComplex p)) := by
    rw [Em]
    exact (map_subst (h:=j) (HasSubst.of_constantCoeff_zero' (artinHasseLog_constant p)) (exp ℚ_[p])).trans
      (congrArg (subst L) (map_exp j))
  have mapFactor (i : I) : (rescale (a i) E).map h=rescale (u i) ((artinHasseSeries p).map j) := by
    ext n
    rw [coeff_map,coeff_rescale,map_mul,map_pow,coeff_rescale,←Em,coeff_map]
    rfl
  have w : W.map h=subst (C (∑ i,u i)*L) (exp (PadicComplex p)) := by
    simpa only [W,map_prod,mapFactor,L] using
      (show (∏ i,(rescale (a i) E).map h)=_ from
        (Finset.prod_congr rfl (fun i _ ↦ mapFactor i)).trans (artinHasseSeries_orbit p j u σ cyc))
  let v := integralDiscEval h bounded γ small
  have evalE : v E=artinHasseValue p γ := by
    simp only [v,integralDiscEval_apply,E,coeff_mk]; rfl
  have evalFactor (i : I) : v (rescale (a i) E)=artinHasseValue p (γ*u i) := by
    unfold v artinHasseValue
    rw [integralDiscEval_apply]
    apply tsum_congr
    intro n
    rw [coeff_rescale,map_mul,map_pow,mul_pow]
    simp only [E,coeff_mk]
    change u i^n*artinHasseCoefficient p n*γ^n=_
    ring
  have evalW : v W=∏ i,artinHasseValue p (γ*u i) := by simp only [W,map_prod,evalFactor]
  have d := map_dvd v (integralOrbit_pow_dvd h Subtype.val_injective E W e0 e1 w0 L z _ e w m)
  rw [map_sub,map_sub,map_pow,map_pow,map_one,evalE,root,sub_self,zero_dvd_iff,sub_eq_zero,evalW] at d
  exact d

end DimensionGrowth.BettiPhaseGraph
