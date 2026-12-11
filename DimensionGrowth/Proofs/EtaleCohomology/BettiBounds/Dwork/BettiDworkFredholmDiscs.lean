/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkGaussQuotient
import Mathlib.Tactic

/-! The Fredholm determinant has a logarithmic Gauss norm on every
integer disc, vanishing on the unit disc and all smaller discs. -/
@[expose] public noncomputable section
open PowerSeries Filter
open scoped Topology Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {J K : Type} [Fintype J] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

def dworkDiscLog (z : K) (B : ℝ) (F : PowerSeries K) (n : ℤ) :=
  Real.log (gaussNorm (‖·‖ : K → ℝ) 1 (rescale (z^(-n)) F))/B

theorem dworkFredholm_gaussProfile {q : ℕ} (large : 1<q) {G : MvPowerSeries J K} {ρ : ℝ}
    (pos : 0<ρ) (small : ρ<1) (bound : DworkCoefficientBound ρ G)
    {z : K} (contract : ‖z‖≤1) {B : ℝ} (Bpos : 0<B) :
    let F := PowerSeries.mk (dworkFredholmCoeff q G)
    let L := dworkDiscLog z B F
    DworkGaussProfile z B F L ∧ (∀ n,0≤L n) ∧ (∀ n≤0,L n=0) := by
  let F := PowerSeries.mk (dworkFredholmCoeff q G)
  have one : constantCoeff F=1 := by
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_mk,dworkFredholm_constant large pos small bound]
  have atZero (x : K) : coeff 0 (rescale x F)=1 := by rw [coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff,one]
  have peak (x : K) : ∃ v,DworkGaussValue (rescale x F) v := by
    apply dworkGaussValue_exists (by simpa only [coeff_zero_eq_constantCoeff] using atZero x)
    have lim := (dworkFredholm_entire large pos small bound x).tendsto_atTop_zero
    simpa only [F,coeff_rescale,coeff_mk,mul_comm (x^_) _] using lim
  have val (n : ℤ) : DworkGaussValue (rescale (z^(-n)) F) (Real.exp (B*dworkDiscLog z B F n)) := by
    obtain ⟨v,hv⟩ := peak (z^(-n))
    rw [dworkDiscLog,hv.norm,show B*(Real.log v/B)=Real.log v by field_simp,Real.exp_log hv.1]
    exact hv
  refine ⟨val,?_,?_⟩
  · intro n
    have ub := (val n).2.1 0
    rw [atZero,norm_one,Real.one_le_exp_iff] at ub
    exact nonneg_of_mul_nonneg_right ub Bpos
  · intro n hn
    have size : ‖z^(-n)‖≤1 := by
      rw [norm_zpow]
      have h : 0≤-n := by omega
      rw [←Int.toNat_of_nonneg h,zpow_natCast]
      exact pow_le_one₀ (norm_nonneg _) contract
    have gauss : DworkGaussValue (rescale (z^(-n)) F) 1 := by
      refine ⟨zero_lt_one,?_,0,by rw [atZero,norm_one]⟩
      intro i
      rw [coeff_rescale,norm_mul,norm_pow,show coeff i F=dworkFredholmCoeff q G i from coeff_mk ..]
      apply mul_le_one₀ (pow_le_one₀ (norm_nonneg _) size) (norm_nonneg _)
      simpa using dworkFredholmCoeff_bound large pos small bound i 0
    change Real.log _ /B=0
    rw [gauss.norm,Real.log_one,zero_div]

end DimensionGrowth.BettiPhaseGraph
