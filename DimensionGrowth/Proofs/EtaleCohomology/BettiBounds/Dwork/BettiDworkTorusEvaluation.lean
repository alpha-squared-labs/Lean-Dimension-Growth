/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkCoefficientTrace
import Mathlib.Tactic

/-! Cauchy products of the convergent multivariate series defining the
Frobenius splitting product, evaluated at the torus of Teichmüller points. -/
@[expose] public noncomputable section
open Finset MvPowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {F J : Type} [Field F] [Fintype F] [Fintype J] (p : ℕ) [Fact p.Prime] [CharP F p]
variable (j : F →+* dworkResidue p) (x : J → Fˣ)

def dworkTorusEval (G : MvPowerSeries J (PadicComplex p)) :=
  ∑' w,coeff w G*dworkTorusPower p j x w

theorem dworkTorusPower_add (a b : J →₀ ℕ) : dworkTorusPower p j x (a+b)=
    dworkTorusPower p j x a*dworkTorusPower p j x b := by
  simp [dworkTorusPower,pow_add,prod_mul_distrib]

theorem dworkTorusPower_smul (a : J →₀ ℕ) (n : ℕ) : dworkTorusPower p j x (n • a)=
    dworkTorusPower p j x a^n := by
  simp [dworkTorusPower,Finset.prod_pow,pow_mul,Nat.mul_comm n]

theorem dworkTorusEval_one : dworkTorusEval p j x (1 : MvPowerSeries J (PadicComplex p))=1 := by
  simp [dworkTorusEval,coeff_one,ite_mul,dworkTorusPower]

theorem dworkTorusEval_mul {G H : MvPowerSeries J (PadicComplex p)} {ρ : ℝ}
    (pos : 0≤ρ) (small : ρ<1) (g : DworkCoefficientBound ρ G) (h : DworkCoefficientBound ρ H) :
    dworkTorusEval p j x (G*H)=dworkTorusEval p j x G*dworkTorusEval p j x H := by
  let c (V : MvPowerSeries J (PadicComplex p)) (w : J →₀ ℕ) := coeff w V*dworkTorusPower p j x w
  have b {V} (v : DworkCoefficientBound ρ V) (w : J →₀ ℕ) : ‖c V w‖≤ρ^(dworkWeight w) := by
    dsimp only [c]
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (dworkTorusPower_norm p j x w)).trans (v w)
  have sm {V} (v : DworkCoefficientBound ρ V) : Summable (c V) :=
    dworkSummable_of_weight dworkWeight dworkWeight_finite pos small _ (b v)
  let weight (z : (J →₀ ℕ) × (J →₀ ℕ)) := dworkWeight z.1+dworkWeight z.2
  have finite (n : ℕ) : {z | weight z<n}.Finite := by
    apply ((dworkWeight_finite (J:=J) n).prod (dworkWeight_finite (J:=J) n)).subset
    intro z hz
    change dworkWeight z.1+dworkWeight z.2<n at hz
    change dworkWeight z.1<n ∧ dworkWeight z.2<n
    omega
  have pairs : Summable (fun z : (J →₀ ℕ) × (J →₀ ℕ) ↦ c G z.1*c H z.2) := by
    apply dworkSummable_of_weight weight finite pos small
    intro z
    dsimp only [weight]
    rw [norm_mul,pow_add]
    exact mul_le_mul (b g _) (b h _) (norm_nonneg _) (pow_nonneg pos _)
  change (∑' w,c (G*H) w)=(∑' w,c G w)*∑' w,c H w
  rw [(sm g).tsum_mul_tsum_eq_tsum_sum_antidiagonal (sm h) pairs]
  apply tsum_congr
  intro w
  dsimp only [c]
  rw [coeff_mul,sum_mul]
  apply sum_congr rfl
  intro z hz
  rw [←mem_antidiagonal.mp hz,dworkTorusPower_add]
  ring

theorem dworkTorusEval_prod {A : Type} (s : Finset A) (V : A → MvPowerSeries J (PadicComplex p))
    {ρ : ℝ} (pos : 0≤ρ) (small : ρ<1) (bound : ∀ a∈s,DworkCoefficientBound ρ (V a)) :
    dworkTorusEval p j x (∏ a∈s,V a)=∏ a∈s,dworkTorusEval p j x (V a) := by
  induction s using Finset.induction_on with
  | empty => simp [dworkTorusEval_one]
  | insert a s ha ih =>
    have rest := fun i (hi : i∈s) ↦ bound i (mem_insert_of_mem hi)
    rw [prod_insert ha,prod_insert ha,dworkTorusEval_mul p j x pos small (bound a (mem_insert_self ..))
      (DworkCoefficientBound.prod pos s V rest),ih rest]

end DimensionGrowth.BettiPhaseGraph
