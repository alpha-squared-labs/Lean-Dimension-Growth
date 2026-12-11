/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputPolarTest
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankThreeHessianAlternative
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankFourHessianWitness

/-! The geometric alternatives and the arithmetic height bound in the quadric-span count in
effective rank eight. -/

public noncomputable section
namespace DimensionGrowth

/-- Hessian flag bounds at transverse ranks three and four. The rank-four argument gives a
rank-eight point even when the original cubic has a nontrivial vertex. -/
theorem eightVariableHessian_of_flagHeight (height : Claim.hessianFlagHeight) :
    Claim.eightVariableHessian := by
  apply eightVariableHessian_of_rankFourAlternative height
  rintro K _ _ n _ F eff geo _ A S H flag width ⟨E,output⟩ failed
  have hom := geo.1.map (algebraMap K (Alg K))
  have radical := binaryOutput_radical_le_of_failedTest hom flag output (by decide) failed
  exact Or.inr (rankFourHessian_of_radicalInOutputKernel hom ((effective_baseChange F).trans eff)
    flag width output radical)

/-- The height estimates of `Claim.eightVariableHessian` over every fixed number field. -/
theorem eightVariableHessian_bound : Claim.eightVariableHessian :=
  eightVariableHessian_of_flagHeight hessianFlagHeight

end DimensionGrowth
