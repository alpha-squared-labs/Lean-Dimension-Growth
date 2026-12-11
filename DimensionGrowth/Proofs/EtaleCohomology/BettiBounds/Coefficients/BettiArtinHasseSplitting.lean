/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiArtinHasseLog
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiPadicScaledExp
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkMatrixMinors
public import Mathlib.NumberTheory.Padics.Complex

/-! Integrality of the actual Artin–Hasse exponential and coefficient
decay after scaling its variable. This supplies (2.5) for the formal
splitting product over the original p-adic coefficient field. -/
@[expose] public noncomputable section
open PowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

theorem artinHasseSeries_integral (p : ℕ) [Fact p.Prime] :
    ∃ A : PowerSeries ℤ_[p], map PadicInt.Coe.ringHom A=artinHasseSeries p := by
  obtain ⟨G,h⟩ := padicScaledExp_congr_one p
  exact dworkSeries_integral p _ (artinHasseSeries_constant p) G
    ((artinHasseSeries_frobenius p).trans (congrArg _ h))

theorem artinHasse_coeff_norm (p : ℕ) [Fact p.Prime] (n : ℕ) : ‖coeff n (artinHasseSeries p)‖≤1 := by
  obtain ⟨A,h⟩ := artinHasseSeries_integral p
  rw [←h,coeff_map]
  exact (coeff n A).property

def artinHasseSplitting (p : ℕ) [Fact p.Prime] (γ : PadicComplex p) : PowerSeries (PadicComplex p) :=
  rescale γ (map (algebraMap ℚ_[p] (PadicComplex p)) (artinHasseSeries p))

theorem artinHasseSplitting_coeff (p : ℕ) [Fact p.Prime] (γ : PadicComplex p) (n : ℕ) :
    ‖coeff n (artinHasseSplitting p γ)‖≤‖γ‖^n := by
  rw [artinHasseSplitting,coeff_rescale,coeff_map,norm_mul,norm_pow]
  have embed (x : ℚ_[p]) : ‖algebraMap ℚ_[p] (PadicComplex p) x‖=‖x‖ := PadicComplex.norm_extends' p x
  rw [embed]
  exact mul_le_of_le_one_right (by positivity) (artinHasse_coeff_norm p n)

/-- The entire formal splitting product of nonconstant monomials uses
the actual Artin–Hasse coefficients for any integral lifts. -/
theorem artinHasseSplittingProduct_bound {J k : Type} [Fintype J] [Field k] (p : ℕ) [Fact p.Prime]
    (f : MvPolynomial J k) (D : ℕ) (deg : f.totalDegree≤D) (a : k → PadicComplex p) (intA : ∀ c,‖a c‖≤1)
    (γ : PadicComplex p) (ρ : ℝ) (nonneg : 0≤ρ) (bounded : ρ≤1) (scale : ‖γ‖≤ρ^D) :
    DworkCoefficientBound ρ (∏ w ∈ f.support.erase 0,dworkMonomialFactor
      (fun n ↦ coeff n (artinHasseSplitting p γ)) (a (f.coeff w)) w) := by
  apply dworkSplittingProduct_bound f D deg a intA ρ nonneg bounded
  intro n
  exact (artinHasseSplitting_coeff p γ n).trans ((pow_le_pow_left₀ (norm_nonneg _) scale n).trans_eq (pow_mul ρ D n).symm)

end DimensionGrowth.BettiPhaseGraph
