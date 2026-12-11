/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPositiveOutputReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryBranchCount

/-! Removing the two nonsingular-output Hessian branches from the remaining positive-output
estimate in the quadric-span count in effective rank nine, in the original projective height. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- The geometric flags counted by the rank-six and exceptional rank-five
arguments. The normal hyperplane is defined over the original field. -/
def nineNonsingularHessianBranch {K : Type} [Field K] {n : ℕ} (F : Poly K n) : Prop :=
  ∃ (H : Submodule K (Vec K n)) (A E S : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
    normalFlag (geometric F) A S (baseSpace H) R ∧ finrank (Alg K) S + 3 = n ∧
    oneBinaryOutput (geometric F) E S (baseSpace H) ∧ (R = 6 ∨ (R = 5 ∧
      ∃ l : Vec (Alg K) n →ₗ[Alg K] Alg K, baseSpace H = l.ker ∧
        ∀ a ∈ A, ∃ c : Alg K, ∀ x, eval x (polar (geometric F) a) = c * (l x)^2))

theorem nineVariableQuadricSpan_of_remainingPositiveFlags (seven : Claim.cubicSevenfolds)
    (ind : Claim.fixedFamilyInduction) (strong : Claim.strongCoefficientCutoff)
    (flags : Claim.descendedQuadricFlag) (sectionBound : Claim.invariantVertexSmallHeight)
    (det : Claim.hessianFlagHeight)
    (remaining : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n →
      ∃ M ≥ (1 : ℝ), withEpsilon K n (fun F B ↦ effective F = 9 ∧ singularCodim F 3 ∧ quadricSpan F ∧
        coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧ ¬ nineNonsingularHessianBranch F ∧
        ∃ H : Submodule K (Vec K n), (∀ Z, maxSingularComponent (geometric F) Z → Z ⊆ (baseSpace H : Set _)) ∧
          positiveBinaryFlag (geometric F) (baseSpace H))) : Claim.nineVariableQuadricSpan := by
  apply nineVariableQuadricSpan_of_positiveFlags seven ind strong flags sectionBound
  intro K _ _ n hn
  obtain ⟨a,ha,rest⟩ := remaining K n hn
  obtain ⟨b,_,known⟩ := nineBinaryHessianBranches_projective det sectionBound K n hn
  refine ⟨max a b, ha.trans (le_max_left ..), ?_⟩
  intro ε posε
  obtain ⟨C,hC,count⟩ := (rest.union known) ε posε
  refine ⟨C,hC,?_⟩
  rintro F geo B big ⟨rank,cod,span,height,free,pos⟩
  have shrink {r : ℝ} (hr : r ≤ max a b) : shortFree F (r*B) := fun x hx ↦
    free x ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right hr (by linarith))⟩
  apply count F geo B big
  by_cases branch : nineNonsingularHessianBranch F
  · exact Or.inr ⟨rank,cod,height,shrink (le_max_right ..),branch⟩
  exact Or.inl ⟨rank,cod,span,height,shrink (le_max_left ..),branch,pos⟩

end DimensionGrowth
