/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkIntegralCriterion
public import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! The correction factor exp(pX) in the Artin–Hasse Frobenius equation
is congruent to one modulo p, including when p=2. -/
@[expose] public noncomputable section
open PowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

private theorem factorialIntegral (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ‖(p:ℚ_[p])^n*((n+1).factorial:ℚ_[p])⁻¹‖≤1 := by
  let hp := (Fact.out : p.Prime)
  have pn : (p:ℚ_[p])≠0 := by exact_mod_cast hp.ne_zero
  have fn : ((n+1).factorial:ℚ_[p])≠0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [Padic.norm_le_one_iff_val_nonneg,Padic.valuation_mul (pow_ne_zero _ pn) (inv_ne_zero fn),
    Padic.valuation_pow,Padic.valuation_p,Padic.valuation_inv,Padic.valuation_natCast,mul_one]
  have lt := multiplicity_factorial_lt_of_ne_zero p (Nat.succ_ne_zero n)
  change multiplicity p (n+1).factorial < n+1 at lt
  omega

theorem padicScaledExp_congr_one (p : ℕ) [Fact p.Prime] :
    ∃ G : PowerSeries ℤ_[p], rescale (p:ℚ_[p]) (exp ℚ_[p])=
      map PadicInt.Coe.ringHom (1+C (p:ℤ_[p])*G) := by
  let g : ℕ → ℤ_[p]
    | 0 => 0
    | n+1 => ⟨(p:ℚ_[p])^n*((n+1).factorial:ℚ_[p])⁻¹,factorialIntegral p n⟩
  refine ⟨mk g,?_⟩
  ext n
  rw [coeff_rescale,coeff_exp,coeff_map,map_add,coeff_C_mul]
  cases n with
  | zero => simp [g]
  | succ n =>
    simp [g,pow_succ,one_div,coeff_one]
    change _=(p:ℚ_[p])*((p:ℚ_[p])^n*((n+1).factorial:ℚ_[p])⁻¹)
    ring

end DimensionGrowth.BettiPhaseGraph
