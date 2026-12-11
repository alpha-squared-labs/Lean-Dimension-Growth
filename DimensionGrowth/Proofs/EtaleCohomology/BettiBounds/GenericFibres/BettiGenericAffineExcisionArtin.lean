/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericAffineExcisionCoefficient
import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricAffineVanishing

/-! The geometric affine bound in the sheaf universe used for compact excision. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag

theorem geometricAffine_excisionBound {k : Type} [Field k] [IsSepClosed k] [NeZero (2:k)]
    {W : Scheme.{0}} [IsAffine W] (g : W ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    (n : ℕ) (dim : topologicalKrullDim W ≤ n) (a : ℕ) : binarySheafBound W a n :=
  fourierGeometricAffineVanishing n k g dim a

end DimensionGrowth.BettiPhaseGraph.GenericFlag
