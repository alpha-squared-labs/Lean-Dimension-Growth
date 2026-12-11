/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkMonomialEvaluation
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkOriginalTorusSum
import Mathlib.Tactic

/-! All monomials and all Frobenius conjugates of the original
polynomial give a convergent multivariate series on the unit polydisc. -/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {k J : Type} [Field k] [Fintype J] (p : ℕ) [Fact p.Prime]

def dworkOrbitProduct (γ : PadicComplex p) (c : (J →₀ ℕ) → PadicComplex p)
    (s : Finset (J →₀ ℕ)) (e : ℕ) : MvPowerSeries J (PadicComplex p) :=
  ∏ w∈s,∏ i : Fin e,dworkAnalyticFactor p γ (c w^(p^i.val)) ((p^i.val) • w)

theorem dworkOrbitProduct_decay (γ : PadicComplex p) (small : ‖γ‖<1) (c : (J →₀ ℕ) → PadicComplex p)
    (unit : ∀ w,‖c w‖≤1) (s : Finset (J →₀ ℕ)) (e : ℕ) :
    ∃ ρ : ℝ,0<ρ ∧ ρ<1 ∧ ∀ w∈s,∀ i : Fin e,DworkCoefficientBound ρ
      (dworkAnalyticFactor p γ (c w^(p^i.val)) ((p^i.val) • w)) := by
  let D := p^e*s.sup dworkWeight+1
  let t := (1+‖γ‖)/2
  have tpos : 0<t := by dsimp [t]; positivity
  have lt : t<1 := by dsimp [t]; linarith
  have Dpos : 0<D := Nat.succ_pos _
  let ρ := t^((D:ℝ)⁻¹)
  have pos : 0<ρ := Real.rpow_pos_of_pos tpos _
  have small' : ρ<1 := (Real.rpow_lt_one_iff_of_pos tpos).mpr (Or.inr ⟨lt,by positivity⟩)
  have scale : ‖γ‖≤ρ^D := by
    rw [show ρ^D=t from Real.rpow_inv_natCast_pow tpos.le Dpos.ne']
    dsimp [t]
    linarith
  refine ⟨ρ,pos,small',?_⟩
  intro w hw i
  apply dworkAnalyticFactor_bound p _ _ small _ _ D _ pos.le small'.le scale
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (unit w)
  · rw [dworkWeight_smul]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right (Fact.out : p.Prime).pos i.isLt.le)
      (le_sup (f:=dworkWeight) hw)).trans (Nat.le_succ _)

theorem dworkOrbitProduct_eval {F : Type} [Field F] [Fintype F] [CharP F p] (j : F →+* dworkResidue p)
    (x : J → Fˣ) (γ : PadicComplex p) (small : ‖γ‖<1) (c : (J →₀ ℕ) → PadicComplex p)
    (unit : ∀ w,‖c w‖≤1) (s : Finset (J →₀ ℕ)) (e : ℕ) :
    dworkTorusEval p j x (dworkOrbitProduct p γ c s e)=
      ∏ w∈s,∏ i : Fin e,artinHasseValue p (γ*(c w*dworkTorusPower p j x w)^(p^i.val)) := by
  obtain ⟨ρ,pos,lt,bound⟩ := dworkOrbitProduct_decay p γ small c unit s e
  unfold dworkOrbitProduct
  rw [dworkTorusEval_prod p j x s _ pos.le lt (fun w hw ↦ DworkCoefficientBound.prod pos.le _ _ (fun i _ ↦ bound w hw i))]
  apply prod_congr rfl
  intro w hw
  rw [dworkTorusEval_prod p j x _ _ pos.le lt (fun i _ ↦ bound w hw i)]
  apply prod_congr rfl
  intro i _
  rw [dworkAnalyticFactor_eval,dworkTorusPower_smul,mul_pow,mul_assoc]

end DimensionGrowth.BettiPhaseGraph
