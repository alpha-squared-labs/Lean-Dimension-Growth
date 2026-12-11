/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.FiveMovingPencilCount
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.FourMovingModel
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! The full `Claim.codimensionTwoSpan` implication over every fixed number field, without
a bound on the original vertex dimension. -/

public noncomputable section
namespace DimensionGrowth

/-- The rank-four family outside the explicit `Claim.movingEightModel` model is empty;
the genuinely rank-five families satisfy the rectangular bound. -/
theorem codimensionTwoSpan_fromNormalPencils : Inference.codimensionTwoSpan := by
  intro hilbert small linear moving rect seven ind large regular six strong frames
  apply codimensionTwoSpan_of_rankFourEstimate hilbert small large linear regular moving six seven strong ind frames rect
  intro K _ _ n ε _
  refine ⟨1,zero_lt_one,?_⟩
  rintro F _ _ _ ⟨_,_,outside,P,eff,presentation,minimum,block⟩
  exact (outside (P.fourMovingBlock_movingEight ((effective_baseChange F).trans eff) presentation minimum block)).elim

end DimensionGrowth
