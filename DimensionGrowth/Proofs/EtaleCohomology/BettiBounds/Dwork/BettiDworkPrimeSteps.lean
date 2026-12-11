/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkExteriorIteration
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkOrbitIteration
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkOrbitIteration
import Mathlib.Tactic

/-! Factor the q-Frobenius over a degree-a finite field into a actual
p-Frobenius steps. Each conjugate acts at the same sharp weight scale. -/
@[expose] public noncomputable section
open Finset MvPowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {J : Type} [Fintype J] (p : ℕ) [Fact p.Prime]

def dworkPrimeMultiplier (γ : PadicComplex p) (c : (J →₀ ℕ) → PadicComplex p)
    (s : Finset (J →₀ ℕ)) (i : ℕ) :=
  ∏ w∈s,dworkAnalyticFactor p γ (c w^(p^i)) w

theorem dworkPrimeSteps_orbit (γ : PadicComplex p) (c : (J →₀ ℕ) → PadicComplex p) (s : Finset (J →₀ ℕ))
    (H : MvPowerSeries J (PadicComplex p)) (m : ℕ) :
    dworkFrobeniusSequence p (dworkPrimeMultiplier p γ c s) H m=
      dworkFrobenius (p^m) (dworkOrbitProduct p γ c s m) H := by
  induction m with
  | zero => ext w; simp [dworkFrobeniusSequence,dworkFrobenius,dworkOrbitProduct]
  | succ m ih =>
    rw [dworkFrobeniusSequence,ih]
    unfold dworkFrobenius
    rw [←dworkExtract_expand_mul (p^m) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),dworkExtract_comp,pow_succ]
    congr 1
    rw [orbit_range,orbit_range,prod_range_succ,dworkPrimeMultiplier,map_prod]
    simp_rw [dworkAnalyticFactor_expand]
    ring

theorem dworkPrimeMultiplier_bound {γ : PadicComplex p} (small : ‖γ‖<1) (c : (J →₀ ℕ) → PadicComplex p)
    (integral : ∀ w,‖c w‖≤1) (s : Finset (J →₀ ℕ)) (D : ℕ) (degree : ∀ w∈s,dworkWeight w≤D)
    {ρ : ℝ} (pos : 0≤ρ) (one : ρ≤1) (scale : ‖γ‖≤ρ^D) (m : ℕ) :
    DworkCoefficientBound ρ (dworkPrimeMultiplier p γ c s m) := by
  apply DworkCoefficientBound.prod pos
  intro w hw
  apply dworkAnalyticFactor_bound p γ _ small _ w D (degree w hw) pos one scale
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (integral w)

end DimensionGrowth.BettiPhaseGraph
