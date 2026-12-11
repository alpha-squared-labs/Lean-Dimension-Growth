/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkFredholmCoefficients
import Mathlib.Tactic

/-! The Fredholm series of the Frobenius extraction matrix converges
at every point, and its coefficients are the limits of finite sections. -/
@[expose] public noncomputable section
open Finset Filter MvPowerSeries
open scoped Topology Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {J K : Type} [Fintype J] [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

theorem dworkFredholm_entire {q : ℕ} (hq : 1<q) {G : MvPowerSeries J K} {ρ : ℝ} (pos : 0<ρ)
    (small : ρ<1) (bound : DworkCoefficientBound ρ G) (x : K) :
    Summable (fun n : ℕ ↦ ‖dworkFredholmCoeff q G n*x^n‖) := by
  let a := ρ^(q-1)
  have ap : 0≤a := pow_nonneg pos.le _
  have al : a<1 := pow_lt_one₀ pos.le small (by omega)
  have lim : Tendsto (fun k : ℕ ↦ a^k*‖x‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ap al).mul_const ‖x‖
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds zero_lt_one)).exists
  let N := (dworkWeight_finite (J:=J) k).toFinset.card
  rw [←summable_nat_add_iff N]
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) _ ((summable_geometric_of_lt_one
    (mul_nonneg (pow_nonneg ap k) (norm_nonneg x)) hk).mul_right (‖x‖^N))
  intro n
  have h := dworkFredholmCoeff_bound hq pos small bound (n+N) k
  change ‖dworkFredholmCoeff q G (n+N)‖≤a^(k*(n+N-N)) at h
  rw [Nat.add_sub_cancel,pow_mul] at h
  rw [norm_mul,norm_pow,pow_add,mul_pow]
  exact (mul_le_mul_of_nonneg_right h (mul_nonneg (by positivity) (by positivity))).trans_eq (mul_assoc ..).symm

theorem dworkFredholmCoeff_sections {q : ℕ} (hq : 1<q) {G : MvPowerSeries J K} {ρ : ℝ}
    (pos : 0<ρ) (small : ρ<1) (bound : DworkCoefficientBound ρ G) (n : ℕ) :
    Tendsto (fun T : Finset (J →₀ ℕ) ↦ ∑ s∈T.powersetCard n,dworkSignedMinor q G s)
      atTop (𝓝 (dworkFredholmCoeff q G n)) := by
  classical
  have exhaust : Tendsto (fun T : Finset (J →₀ ℕ) ↦ T.powerset) atTop atTop := by
    apply tendsto_atTop.mpr
    intro U
    filter_upwards [eventually_ge_atTop (U.biUnion id)] with T h s hs
    exact mem_powerset.mpr (fun i hi ↦ h (mem_biUnion.mpr ⟨s,hs,hi⟩))
  have lim := (dworkFredholmCoeff_summable hq pos small bound n).hasSum.comp exhaust
  unfold dworkFredholmCoeff
  convert lim using 1
  funext T
  change (∑ s∈T.powersetCard n,dworkSignedMinor q G s)=∑ s∈T.powerset,if s.card=n then dworkSignedMinor q G s else 0
  rw [←sum_filter]
  congr 1
  ext s
  simp [mem_powersetCard]

end DimensionGrowth.BettiPhaseGraph
