/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.OrdinaryOpenCutoff

/-! The ordinary displacements for one open and one finite cutoff at the
original prime ideals.  The diagonal is recovered on the same cutoff. -/
@[expose] public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.MovingEightPair

def ordinaryAverage {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly (𝓞 K) n) (I J : Ideal (𝓞 K)) [J.IsMaximal] [Fintype (𝓞 K ⧸ J)]
    (B A U : ℝ) : letI := Ideal.Quotient.field J; Set (Vec (Alg (𝓞 K ⧸ J)) n) → Prop := by
  letI := Ideal.Quotient.field J
  intro O
  let red := fun x : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk J) ∘ x
  let G := map (Ideal.Quotient.mk J) F
  let g := fun x ↦ (centered G {y | geomGrid O y} (red x)).re
  exact ∃ (W : Vec (𝓞 K) n → ℝ) (f : Vec (𝓞 K) n →₀ ℝ),
    (∀ x, 0≤W x ∧ W x≤1) ∧ (∀ x, f x=W x*g x) ∧
    (∀ x, (∀ i, integralWidth (x i:K) B) → f x=g x) ∧
    (∀ x∈f.support, ∀ i, integralWidth (x i:K) (A*B)) ∧
    ∀ D : Finset (Vec (𝓞 K) n), (D : Set _) ⊆ shiftPool n I B →
      (∀ h∈D, red h∉vertex G) →
      (∑ h∈D, |finiteShiftPair f f h|)/(B^(1/5:ℝ))^n ≤ U*B^((n:ℝ)-16/5)

end DimensionGrowth.MovingEightPair
