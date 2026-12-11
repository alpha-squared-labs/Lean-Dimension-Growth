/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-! The integral direction of the Dieudonné–Dwork criterion for a
normalized series over Q_p. This is used for the coefficients of the
Artin–Hasse exponential before the scaling in (2.5). -/
@[expose] public noncomputable section
open Finset PowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

private theorem firstCoeff_mul {R : Type} [CommRing R] (F G : PowerSeries R) (n : ℕ)
    (zero : ∀ j<n,coeff j F=0) : coeff n (G*F)=constantCoeff G*coeff n F := by
  rw [coeff_mul]
  refine (sum_eq_single (0,n) ?_ ?_).trans ?_
  · intro x hx diff
    have sum := mem_antidiagonal.mp hx
    have lt : x.2<n := by by_contra! ge; exact diff (Prod.ext (by omega) (by omega))
    simp [zero x.2 lt]
  · simp
  · rw [coeff_zero_eq_constantCoeff]

private theorem firstCoeff_pow {R : Type} [CommRing R] (F H : PowerSeries R) (p n : ℕ)
    (f0 : constantCoeff F=1) (h0 : constantCoeff H=1) (lower : ∀ j<n,coeff j F=coeff j H) :
    coeff n (F^p)-coeff n (H^p)=p*(coeff n F-coeff n H) := by
  rw [←map_sub,←geom_sum₂_mul,firstCoeff_mul _ _ n (fun j hj ↦ by simp [lower j hj])]
  simp [f0,h0]

private theorem residuePower (p : ℕ) [Fact p.Prime] (H : PowerSeries ℤ_[p]) :
    map PadicInt.toZMod (expand p (Fact.out : p.Prime).ne_zero H)=map PadicInt.toZMod (H^p) := by
  rw [map_expand,map_pow]
  have eq := map_frobenius_expand (R:=ZMod p) p (Fact.out : p.Prime).ne_zero (f:=map PadicInt.toZMod H)
  simpa [ZMod.frobenius_zmod] using eq

/-- If the p-th power differs from the Frobenius substitution by an
integral factor congruent to one modulo p, every coefficient is integral. -/
theorem dworkSeries_integral (p : ℕ) [Fact p.Prime] (F : PowerSeries ℚ_[p]) (f0 : constantCoeff F=1)
    (G : PowerSeries ℤ_[p])
    (comparison : F^p=expand p (Fact.out : p.Prime).ne_zero F*
      map PadicInt.Coe.ringHom (1+C (p:ℤ_[p])*G)) :
    ∃ A : PowerSeries ℤ_[p],map PadicInt.Coe.ringHom A=F := by
  let inc : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  let hp := (Fact.out : p.Prime)
  have integral (n : ℕ) : ∃ a : ℤ_[p],inc a=coeff n F := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases z : n=0
      · subst n; exact ⟨1,by simp [coeff_zero_eq_constantCoeff,f0]⟩
      let H : PowerSeries ℤ_[p] := mk fun j ↦ if h : j<n then (ih j h).choose else 0
      have lower (j : ℕ) (hj : j<n) : coeff j F=coeff j (map inc H) := by
        simpa [H,hj] using (ih j hj).choose_spec.symm
      have h0 : constantCoeff (map inc H)=1 := by rw [←coeff_zero_eq_constantCoeff_apply,←lower 0 (by omega),coeff_zero_eq_constantCoeff,f0]
      have powdiff := firstCoeff_pow F (map inc H) p n f0 h0 lower
      let U : PowerSeries ℤ_[p] := 1+C (p:ℤ_[p])*G
      let E := expand p hp.ne_zero H * U-H^p
      have expandEq (i : ℕ) (hi : i≤n) :
          coeff i (expand p hp.ne_zero F)=coeff i (map inc (expand p hp.ne_zero H)) := by
        rw [map_expand,coeff_expand,coeff_expand]
        split_ifs
        · apply lower
          by_cases zi : i=0
          · simp [zi]; omega
          · exact (Nat.div_lt_self (Nat.pos_of_ne_zero zi) hp.one_lt).trans_le hi
        · rfl
      have eq : coeff n (F^p)=coeff n (map inc (expand p hp.ne_zero H*U)) := by
        rw [comparison,(map inc).map_mul,coeff_mul,coeff_mul]
        apply sum_congr rfl
        intro x hx
        have le := mem_antidiagonal.mp hx
        exact congrArg (· * coeff x.2 (map inc U)) (expandEq x.1 (by omega))
      have diff : inc (coeff n E)=(p:ℚ_[p])*coeff n F := by
        rw [show inc (coeff n E)=coeff n (map inc (expand p hp.ne_zero H*U))-coeff n ((map inc H)^p) by
          simp only [E,←(map inc).map_pow,coeff_map,map_sub]]
        rw [←eq,powdiff]
        simp [H]
      have red : map PadicInt.toZMod E=0 := by
        have modzero : (p:PowerSeries (ZMod p))=0 := by
          rw [←map_natCast (C : ZMod p →+* PowerSeries (ZMod p)),ZMod.natCast_self,map_zero]
        simp only [E,U,map_sub,map_mul,map_add,map_one,map_natCast,modzero,
          zero_mul,add_zero,mul_one,sub_eq_zero]
        exact residuePower p H
      have kern : coeff n E∈RingHom.ker PadicInt.toZMod := by rw [RingHom.mem_ker,←coeff_map,red]; simp
      rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at kern
      obtain ⟨b,hb⟩ := kern
      refine ⟨b,mul_left_cancel₀ (show (p:ℚ_[p])≠0 by exact_mod_cast hp.ne_zero) ?_⟩
      simpa [hb] using diff
  choose a ha using integral
  exact ⟨mk a,by ext n; simpa [inc] using ha n⟩

end DimensionGrowth.BettiPhaseGraph
