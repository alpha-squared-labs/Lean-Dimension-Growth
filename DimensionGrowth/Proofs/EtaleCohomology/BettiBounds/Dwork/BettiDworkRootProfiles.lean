/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkGaussQuotient
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkRationalFactors
import Mathlib.Tactic

/-! A reciprocal root contributes max(n - slope,0) to the normalized
logarithmic Gauss norm at the n-th disc. -/
@[expose] public noncomputable section
open PowerSeries Finset
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {K : Type} [NormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
theorem dworkLinearFactor_gauss (a x : K) :
    DworkGaussValue (rescale x (1-C a*PowerSeries.X)) (max 1 (‖x‖*‖a‖)) := by
  let F : PowerSeries K := rescale x (1-C a*PowerSeries.X)
  have c0 : coeff 0 F=1 := by simp [F]
  have c1 : ‖coeff 1 F‖=‖x‖*‖a‖ := by
    unfold F
    rw [coeff_rescale,map_sub,coeff_one,coeff_C_mul,coeff_X]
    simp [norm_mul]
  have rest (n : ℕ) (h : 1<n) : coeff n F=0 := by
    unfold F
    rw [coeff_rescale,map_sub,coeff_one,coeff_C_mul,coeff_X]
    simp [show n≠0 by omega,show n≠1 by omega]
  refine ⟨lt_of_lt_of_le zero_lt_one (le_max_left ..),?_,?_⟩
  · intro n
    rcases n with _ | n
    · simpa [c0] using (le_max_left 1 (‖x‖*‖a‖))
    · cases n with
      | zero => exact c1.le.trans (le_max_right ..)
      | succ n => change ‖coeff _ F‖≤_; rw [rest _ (by omega),norm_zero]; positivity
  · by_cases h : 1≤‖x‖*‖a‖
    · exact ⟨1,c1.trans (max_eq_right h).symm⟩
    · exact ⟨0,by change ‖coeff 0 F‖=_; rw [c0,norm_one,max_eq_left (le_of_not_ge h)]⟩

omit [IsUltrametricDist K] in
theorem dworkLinearFactor_profile {q : K} {B : ℝ} (pos : 0<B) (size : ‖q‖=Real.exp (-B))
    (a : K) (live : a≠0) :
    DworkGaussProfile q B (1-C a*PowerSeries.X) (fun n ↦ max ((n:ℝ)-(-Real.log ‖a‖/B)) 0) := by
  intro n
  have xx : ‖q^(-n)‖*‖a‖=Real.exp (B*((n:ℝ)-(-Real.log ‖a‖/B))) := by
    rw [norm_zpow,size,←Real.exp_intCast_mul]
    conv_lhs => rhs; rw [←Real.exp_log (norm_pos_iff.mpr live)]
    rw [←Real.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have h := dworkLinearFactor_gauss a (q^(-n))
  rw [xx] at h
  by_cases sign : 0≤(n:ℝ)-(-Real.log ‖a‖/B)
  · simpa only [max_eq_left sign,max_eq_right (Real.one_le_exp (mul_nonneg pos.le sign))] using h
  · simpa only [max_eq_right (le_of_not_ge sign),mul_zero,Real.exp_zero,
      max_eq_left (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos pos.le (le_of_not_ge sign)))] using h

theorem dworkRootFactors_profile {q : K} {B : ℝ} (pos : 0<B) (size : ‖q‖=Real.exp (-B))
    {I : Type} [Fintype I] (a : I → K) (live : ∀ i,a i≠0) :
    DworkGaussProfile q B (dworkRootFactors a)
      (fun n ↦ ∑ i,max ((n:ℝ)-(-Real.log ‖a i‖/B)) 0) := by
  let s : Finset I := univ
  change DworkGaussProfile q B (∏ i∈s,(1-C (a i)*PowerSeries.X)) _
  suffices h : ∀ T : Finset I,DworkGaussProfile q B (∏ i∈T,(1-C (a i)*PowerSeries.X))
      (fun n ↦ ∑ i∈T,max ((n:ℝ)-(-Real.log ‖a i‖/B)) 0) from h s
  intro T
  induction T using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty]; exact dworkGaussProfile_one q B
  | insert i T no ih =>
    simp only [prod_insert no,sum_insert no]
    exact (dworkLinearFactor_profile pos size (a i) (live i)).mul ih

end DimensionGrowth.BettiPhaseGraph
