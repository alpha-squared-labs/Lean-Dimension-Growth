/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiArtinHasseSplitting
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiPadicPrimitiveRoot
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiPadicUnitDiscInverse

/-! Choose a splitting parameter in C_p by inverting E_p(X)-1 on the
open unit disc at a prescribed primitive p-th root minus one. -/
@[expose] public noncomputable section
open Finset PowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

def artinHasseCoefficient (p : ℕ) [Fact p.Prime] (n : ℕ) : PadicComplex p :=
  algebraMap ℚ_[p] (PadicComplex p) (coeff n (artinHasseSeries p))

def artinHasseValue (p : ℕ) [Fact p.Prime] (x : PadicComplex p) :=
  ∑' n : ℕ,artinHasseCoefficient p n*x^n

theorem artinHasseCoefficient_bound (p : ℕ) [Fact p.Prime] (n : ℕ) : ‖artinHasseCoefficient p n‖≤1 :=
  (PadicComplex.norm_extends' p _).le.trans (artinHasse_coeff_norm p n)

theorem artinHasseValue_summable (p : ℕ) [Fact p.Prime] (x : PadicComplex p) (small : ‖x‖<1) :
    Summable (fun n : ℕ ↦ artinHasseCoefficient p n*x^n) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) small)
  intro n
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_left (by positivity) (artinHasseCoefficient_bound p n)

theorem artinHasseValue_linear_tail (p : ℕ) [Fact p.Prime] (x : PadicComplex p) (small : ‖x‖<1) :
    artinHasseValue p x=1+x+∑' n : ℕ,artinHasseCoefficient p (n+2)*x^(n+2) := by
  have s := (artinHasseValue_summable p x small).sum_add_tsum_nat_add 2
  have zero : artinHasseCoefficient p 0=1 := by simp [artinHasseCoefficient,coeff_zero_eq_constantCoeff,artinHasseSeries_constant]
  have one : artinHasseCoefficient p 1=1 := by simp [artinHasseCoefficient,artinHasseSeries_linear]
  simpa only [artinHasseValue,sum_range_succ,sum_range_zero,zero_add,zero,one,pow_zero,pow_one,mul_one,one_mul]
    using s.symm

theorem artinHasseValue_linear_error (p : ℕ) [Fact p.Prime] (x : PadicComplex p) (small : ‖x‖<1) :
    ‖artinHasseValue p x-(1+x)‖≤‖x‖^2 := by
  rw [artinHasseValue_linear_tail p x small,add_sub_cancel_left]
  exact integralSeries_tail_bound _ (fun n ↦ artinHasseCoefficient_bound p (n+2)) x small

/-- A specified primitive root is obtained as E_p(γ), with the norm
required for the Frobenius matrix estimate of (2.5). -/
theorem exists_artinHasseParameter (p : ℕ) [Fact p.Prime] {ζ : PadicComplex p}
    (prim : IsPrimitiveRoot ζ p) :
    ∃ γ : PadicComplex p,artinHasseValue p γ=ζ ∧ ‖γ‖=‖ζ-1‖ ∧ ‖γ‖<1 ∧ ‖γ‖^(p-1)=(p:ℝ)⁻¹ := by
  have small := padicPrimitiveRoot_distance_lt_one p prim
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr (prim.ne_one (Fact.out : p.Prime).one_lt))
  obtain ⟨γ,norm,eq⟩ := exists_integralSeries_inverse (fun n ↦ artinHasseCoefficient p (n+2))
    (fun n ↦ artinHasseCoefficient_bound p _) (ζ-1) pos small
  refine ⟨γ,?_,norm,norm ▸ small,norm ▸ padicPrimitiveRoot_distance_pow p prim⟩
  rw [artinHasseValue_linear_tail p γ (norm ▸ small),add_assoc,eq]
  ring

end DimensionGrowth.BettiPhaseGraph
