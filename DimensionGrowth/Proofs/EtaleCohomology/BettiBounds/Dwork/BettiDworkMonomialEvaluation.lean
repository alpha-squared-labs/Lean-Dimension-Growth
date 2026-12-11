/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkTorusEvaluation
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiArtinHasseParameter
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkSplittingProduct
import Mathlib.Tactic

/-! The formal splitting product and its analytic value agree at actual
Teichmüller points. Constant monomials use the value of E_p as a scalar. -/
@[expose] public noncomputable section
open Finset MvPowerSeries IsUltrametricDist
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {J : Type} [Fintype J] (p : ℕ) [Fact p.Prime]

def dworkAnalyticFactor (γ a : PadicComplex p) (w : J →₀ ℕ) : MvPowerSeries J (PadicComplex p) :=
  if w=0 then C (artinHasseValue p (γ*a))
  else dworkMonomialFactor (fun n ↦ PowerSeries.coeff n (artinHasseSplitting p γ)) a w

private theorem artinHasseValue_norm_le_one (y : PadicComplex p) (small : ‖y‖<1) :
    ‖artinHasseValue p y‖≤1 := by
  apply le_of_tendsto (artinHasseValue_summable p y small).hasSum.norm
  apply Filter.Eventually.of_forall
  intro s
  apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro n _
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (artinHasseCoefficient_bound p n)).trans (pow_le_one₀ (norm_nonneg _) small.le)

theorem dworkAnalyticFactor_bound (γ a : PadicComplex p) (small : ‖γ‖<1) (unit : ‖a‖≤1)
    (w : J →₀ ℕ) (D : ℕ) (deg : dworkWeight w≤D) {ρ : ℝ} (pos : 0≤ρ) (one : ρ≤1) (scale : ‖γ‖≤ρ^D) :
    DworkCoefficientBound ρ (dworkAnalyticFactor p γ a w) := by
  by_cases zero : w=0
  · rw [dworkAnalyticFactor,ite_eq_left zero]
    intro t
    rw [coeff_C]
    split_ifs with eqn
    · subst t
      have sc : ‖γ*a‖<1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) unit).trans_lt small
      simpa [dworkWeight] using artinHasseValue_norm_le_one p (γ*a) sc
    · simpa using pow_nonneg pos (dworkWeight t)
  · rw [dworkAnalyticFactor,ite_eq_right zero]
    apply monomialBound pos one D _ _ a unit w deg
    intro n
    exact (artinHasseSplitting_coeff p γ n).trans ((pow_le_pow_left₀ (norm_nonneg _) scale n).trans_eq (pow_mul ρ D n).symm)

theorem dworkAnalyticFactor_eval {F : Type} [Field F] [Fintype F] [CharP F p] (j : F →+* dworkResidue p)
    (x : J → Fˣ) (γ a : PadicComplex p) (w : J →₀ ℕ) :
    dworkTorusEval p j x (dworkAnalyticFactor p γ a w)=artinHasseValue p (γ*a*dworkTorusPower p j x w) := by
  classical
  by_cases live : w=0
  · simp [live,dworkAnalyticFactor,dworkTorusEval,coeff_C,dworkTorusPower,ite_mul]
  let H := dworkAnalyticFactor p γ a w
  let f (t : J →₀ ℕ) := coeff t H*dworkTorusPower p j x t
  have inside : Function.support f⊆Set.range (fun n : ℕ ↦ n • w) := by
    intro t nz
    by_contra miss
    change ¬∃ n : ℕ,n • w=t at miss
    change coeff t H*dworkTorusPower p j x t≠0 at nz
    apply nz
    simp only [H,dworkAnalyticFactor,ite_eq_right live]
    change (if h : ∃ n : ℕ,n • w=t then _ else 0)*_=0
    simp [miss]
  have inj : Function.Injective (fun n : ℕ ↦ n • w)  := by
    obtain ⟨i,hi⟩ : ∃ i,w i≠0 := by by_contra! z; exact live (Finsupp.ext z)
    intro n m hm
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi) (by simpa using DFunLike.congr_fun hm i)
  change (∑' t,f t)=_
  rw [←inj.tsum_eq inside]
  apply tsum_congr
  intro n
  unfold f H
  rw [dworkAnalyticFactor,ite_eq_right live,dworkMonomialFactor_coeff _ _ live,dworkTorusPower_smul,
    artinHasseSplitting,PowerSeries.coeff_rescale,PowerSeries.coeff_map]
  simp only [artinHasseCoefficient,mul_pow]
  ring

end DimensionGrowth.BettiPhaseGraph
