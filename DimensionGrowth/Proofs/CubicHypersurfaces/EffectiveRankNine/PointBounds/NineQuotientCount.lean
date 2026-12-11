/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineQuotientWeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.EffectiveQuotientWidthCount

/-! In at least thirteen original coordinates a short-free cubic with
nine effective variables is counted directly on its original quotient.
The lower bound for the full vertex and the rectangular linear-variable
estimate are uniform over each fixed number field. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Four long vertex directions absorb both possible width budgets
on an essential nine-variable cubic. This works for every singular
codimension and requires no information about its normal flags. -/
theorem nineVariable_largeAmbient_shortFree (boxes : Claim.boxesAndGrid)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (size : 13 ≤ n) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F=9 ∧ coeffHeight F ≤ B^(19/25:ℝ) ∧
      shortFree F (M*B)) := by
  have room : (4:ℝ) ≤ (n-9:ℕ) := by exact_mod_cast (show 4≤n-9 by omega)
  exact effectiveQuotient_shortFree_of_weightSplit boxes K n 8 (by decide) (by omega)
    (9/2) 5 (by norm_num) (by norm_num) ((by norm_num : (19/25:ℝ)*(9/2)≤4).trans room)
    ((by norm_num : (19/25:ℝ)*5≤4).trans room) (fun _ _ ↦ nineVariableCubic_weightSplit)

end DimensionGrowth
