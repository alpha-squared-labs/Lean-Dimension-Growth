/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkGaussProduct
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkDeltaIdentity
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkSlopeDifferences
import Mathlib.Tactic

/-! Logarithms of Gauss norms across discs with scaling parameter q.
A quotient of two convergent series has a well-defined difference of
logarithmic norms, even at radii beyond its first pole. -/
@[expose] public noncomputable section
open Finset PowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {K : Type} [NormedField K] [IsUltrametricDist K]

def DworkGaussProfile (q : K) (B : ℝ) (F : PowerSeries K) (f : ℤ → ℝ) : Prop :=
  ∀ n,DworkGaussValue (rescale (q^(-n)) F) (Real.exp (B*f n))

theorem DworkGaussProfile.mul {q : K} {B : ℝ} {F G : PowerSeries K} {f g : ℤ → ℝ}
    (h : DworkGaussProfile q B F f) (k : DworkGaussProfile q B G g) :
    DworkGaussProfile q B (F*G) (f+g) := by
  intro n
  rw [Pi.add_apply,mul_add,Real.exp_add,map_mul]
  exact (h n).mul (k n)

omit [IsUltrametricDist K] in
theorem dworkGaussProfile_one (q : K) (B : ℝ) :
    DworkGaussProfile q B 1 0 := by
  intro n
  simp only [Pi.zero_apply,mul_zero,Real.exp_zero,map_one]
  refine ⟨zero_lt_one,fun i ↦ ?_,0,by simp⟩
  by_cases h : i=0 <;> simp [coeff_one,h]

omit [IsUltrametricDist K] in
theorem DworkGaussProfile.shift {q : K} (nq : q≠0) {B : ℝ} {F : PowerSeries K} {f : ℤ → ℝ}
    (h : DworkGaussProfile q B F f) : DworkGaussProfile q B (rescale q F) (fun n ↦ f (n-1)) := by
  intro n
  rw [rescale_rescale,show q*q^(-n)=q^(-(n-1)) by
    rw [show -(n-1)=1+(-n) by omega,zpow_add₀ nq,zpow_one]]
  exact h _

omit [IsUltrametricDist K] in
theorem DworkGaussProfile.unique {q : K} {B : ℝ} (nB : B≠0) {F : PowerSeries K} {f g : ℤ → ℝ}
    (h : DworkGaussProfile q B F f) (k : DworkGaussProfile q B F g) : f=g := by
  funext n
  exact mul_left_cancel₀ nB (Real.exp_injective ((h n).norm.symm.trans (k n).norm))

def DworkGaussQuotient (q : K) (B : ℝ) (F : PowerSeries K) (f : ℤ → ℝ) : Prop :=
  ∃ (A C : PowerSeries K) (a c : ℤ → ℝ), F*C=A ∧ DworkGaussProfile q B A a ∧
    DworkGaussProfile q B C c ∧ f=a-c

theorem DworkGaussProfile.quotient {q : K} {B : ℝ} {F : PowerSeries K} {f : ℤ → ℝ}
    (h : DworkGaussProfile q B F f) : DworkGaussQuotient q B F f :=
  ⟨F,1,f,0,mul_one _,h,dworkGaussProfile_one q B,(sub_zero _).symm⟩

theorem DworkGaussQuotient.unique {q : K} {B : ℝ} (nB : B≠0) {F : PowerSeries K} {f g : ℤ → ℝ}
    (h : DworkGaussQuotient q B F f) (k : DworkGaussQuotient q B F g) : f=g := by
  obtain ⟨A,C,a,c,ha,hA,hC,rfl⟩ := h
  obtain ⟨U,V,u,v,hu,hU,hV,rfl⟩ := k
  have same : A*V=U*C := by rw [←ha,←hu]; ring
  have left := hA.mul hV
  rw [same] at left
  have vals := left.unique nB (hU.mul hC)
  abel_nf at vals ⊢
  linear_combination vals

theorem DworkGaussQuotient.delta {q : K} (nq : q≠0) {B : ℝ} {F : PowerSeries K}
    {f : ℤ → ℝ} (one : constantCoeff F=1) (h : DworkGaussQuotient q B F f) :
    DworkGaussQuotient q B (dworkDelta q F) (dworkBackwardDifference f) := by
  obtain ⟨A,C,a,c,eqn,hA,hC,rfl⟩ := h
  have z : constantCoeff (rescale q F)=1 := by
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff,one]
  refine ⟨A*rescale q C,C*rescale q A,a+(fun n ↦ c (n-1)),c+(fun n ↦ a (n-1)),?_,
    hA.mul (hC.shift nq),hC.mul (hA.shift nq),?_⟩
  · rw [←eqn,map_mul,dworkDelta]
    have inv := PowerSeries.inv_mul_cancel (rescale q F) (z ▸ one_ne_zero)
    linear_combination (F*C*rescale q C)*inv
  · funext n
    simp [dworkBackwardDifference]
    ring

omit [IsUltrametricDist K] in
theorem dworkDelta_constant {q : K} {F : PowerSeries K} (one : constantCoeff F=1) :
    constantCoeff (dworkDelta q F)=1 := by
  rw [dworkDelta,map_mul,one,one_mul,constantCoeff_inv,←coeff_zero_eq_constantCoeff_apply,
    coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff,one,inv_one]

theorem DworkGaussQuotient.iterate {q : K} (nq : q≠0) {B : ℝ} {F : PowerSeries K}
    {f : ℤ → ℝ} (one : constantCoeff F=1) (h : DworkGaussQuotient q B F f) (d : ℕ) :
    DworkGaussQuotient q B ((dworkDelta q)^[d] F) (dworkBackwardDifference^[d] f) := by
  induction d generalizing F f with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    exact ih (dworkDelta_constant one) (h.delta nq one)

end DimensionGrowth.BettiPhaseGraph
