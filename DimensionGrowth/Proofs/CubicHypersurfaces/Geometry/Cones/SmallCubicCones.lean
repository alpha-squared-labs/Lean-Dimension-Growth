/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.IndependentSixfolds
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBaseReduction
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilOriginalBoxCount
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibility
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyBaseReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyPlaneCount

/-! The strong coefficient cutoff is sufficient for the last effective
rank in the count for cones over cubic fivefolds and for the resulting count on all bases through
dimension five. -/

public noncomputable section
namespace DimensionGrowth

theorem fivefoldBase_of_strongCutoff (strong : Claim.strongCoefficientCutoff) : Claim.fivefoldBase :=
  fivefoldBase_of_rankTwoResidual strong coarseCoefficientCutoff_proved basesThroughFour_proved
    cubicFivefolds_proved cubicSixfolds_proved shortVertexQuotient resultantCount rectangularCone_of_commonWidths
    quotientMonomials latticeMinima boxesAndGrid_proved nonnormalOrPlaneCubicBase_proved
    (fun K _ _ A hA ↦ fivefoldRankTwo_of_heavyFibres boxesAndGrid_proved latticeMinima K A hA
      (fivefoldHeavyFibreEstimate_of_three rectangularCone_of_commonWidths K A hA.le
        (fivefoldThreeHeavyEstimate_of_planes boxesAndGrid_proved latticeMinima K A
          (fivefoldThreeHeavyPlaneEstimate_of_fullKernel A hA.le (fourCoordinateDivisorEstimate_proof K)))))

theorem basesThroughFive_of_strongCutoff (strong : Claim.strongCoefficientCutoff) : Claim.basesThroughFive :=
  basesThroughFive_of_cases nonnormalOrPlaneCubicBase_proved surfaceBase_proved threefoldBase_proved
    basesThroughFour_proved (fivefoldBase_of_strongCutoff strong)

end DimensionGrowth
