/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkCoefficientTrace
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkMatrixMinors
import Mathlib.Tactic

/-! Infinite Fredholm coefficients of the weighted Frobenius matrix,
defined as convergent sums of its actual finite principal determinants. -/
@[expose] public noncomputable section
open Finset MvPowerSeries IsUltrametricDist
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {J K : Type} [Fintype J] [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

def dworkMinorWeight (s : Finset (J →₀ ℕ)) := ∑ w∈s,dworkWeight w

theorem dworkMinorWeight_finite (n : ℕ) : {s : Finset (J →₀ ℕ) | dworkMinorWeight s<n}.Finite := by
  classical
  let U := (dworkWeight_finite (J:=J) n).toFinset
  apply U.powerset.finite_toSet.subset
  intro s hs
  apply mem_powerset.mpr
  intro w hw
  have h : dworkWeight w≤dworkMinorWeight s := single_le_sum (fun i _ ↦ Nat.zero_le (dworkWeight i)) hw
  exact (dworkWeight_finite n).mem_toFinset.mpr (lt_of_le_of_lt h hs)

def dworkSignedMinor (q : ℕ) (G : MvPowerSeries J K) (s : Finset (J →₀ ℕ)) :=
  (-1:K)^s.card*(Matrix.of fun i j : s ↦ dworkMatrixEntry q G i.val j.val).det

def dworkFredholmCoeff (q : ℕ) (G : MvPowerSeries J K) (n : ℕ) :=
  ∑' s : Finset (J →₀ ℕ),if s.card=n then dworkSignedMinor q G s else 0

omit [CompleteSpace K] in
theorem dworkSignedMinor_norm {q : ℕ} (hq : 1≤q) {G : MvPowerSeries J K} {ρ : ℝ} (pos : 0<ρ)
    (bound : DworkCoefficientBound ρ G) (s : Finset (J →₀ ℕ)) :
    ‖dworkSignedMinor q G s‖≤(ρ^(q-1))^(dworkMinorWeight s) := by
  simpa [dworkSignedMinor,dworkMinorWeight,pow_mul,sum_attach] using
    dworkPrincipalMinor_bound pos bound q hq (fun i : s ↦ i.val)

theorem dworkFredholmCoeff_summable {q : ℕ} (hq : 1<q) {G : MvPowerSeries J K} {ρ : ℝ} (pos : 0<ρ)
    (small : ρ<1) (bound : DworkCoefficientBound ρ G) (n : ℕ) :
    Summable (fun s : Finset (J →₀ ℕ) ↦ if s.card=n then dworkSignedMinor q G s else 0) := by
  apply dworkSummable_of_weight dworkMinorWeight dworkMinorWeight_finite (pow_nonneg pos.le (q-1))
    (pow_lt_one₀ pos.le small (by omega))
  intro s
  split_ifs
  · exact dworkSignedMinor_norm (by omega) pos bound s
  · simpa using pow_nonneg (pow_nonneg pos.le (q-1)) (dworkMinorWeight s)

theorem dworkMinorWeight_lower (s : Finset (J →₀ ℕ)) (k : ℕ) :
    k*(s.card-(dworkWeight_finite (J:=J) k).toFinset.card)≤dworkMinorWeight s := by
  classical
  let U := (dworkWeight_finite (J:=J) k).toFinset
  have count : s.card-U.card≤(s \ U).card := by
    have hs := card_le_card (show s⊆(s \ U)∪U by intro w hw; by_cases h : w∈U <;> simp [h,hw])
    have hu := card_union_le (s \ U) U
    omega
  calc
    _ ≤ k*(s \ U).card := Nat.mul_le_mul_left k count
    _ = ∑ w∈s \ U,k := by simp [Nat.mul_comm]
    _ ≤ ∑ w∈s \ U,dworkWeight w := by
      apply sum_le_sum
      intro w hw
      have notMem := (mem_sdiff.mp hw).2
      simpa [U] using notMem
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ ↦ Nat.zero_le _)

theorem dworkFredholmCoeff_bound {q : ℕ} (hq : 1<q) {G : MvPowerSeries J K} {ρ : ℝ} (pos : 0<ρ)
    (small : ρ<1) (bound : DworkCoefficientBound ρ G) (n k : ℕ) :
    ‖dworkFredholmCoeff q G n‖≤(ρ^(q-1))^(k*(n-(dworkWeight_finite (J:=J) k).toFinset.card)) := by
  let C := (ρ^(q-1))^(k*(n-(dworkWeight_finite (J:=J) k).toFinset.card))
  have cpos : 0≤C := by dsimp [C]; positivity
  apply le_of_tendsto (dworkFredholmCoeff_summable hq pos small bound n).hasSum.norm
  apply Filter.Eventually.of_forall
  intro s
  apply norm_sum_le_of_forall_le_of_nonneg cpos
  intro a _
  split_ifs with card
  · apply (dworkSignedMinor_norm hq.le pos bound a).trans
    exact pow_le_pow_of_le_one (pow_nonneg pos.le _) (pow_le_one₀ pos.le small.le) (card ▸ dworkMinorWeight_lower a k)
  · simpa using cpos

end DimensionGrowth.BettiPhaseGraph
