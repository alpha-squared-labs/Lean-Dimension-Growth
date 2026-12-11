/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.SortedWeightBoundary

/-! A codimension-three singular cubic cannot restrict to a double
linear factor in the lightest coordinate hyperplane. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- In increasing order the second weight plus twice the third must fit
a cubic monomial, even if the original singular locus is geometrically reducible. -/
theorem eightWeight_noDoubleBoundary {K : Type} [Field K] [CharZero K] {G : Poly K 8} {w : Vec ℝ 8}
    (geo : geoForm 3 G) (cod : singularCodim G 3) (weights : normalWeights G w) :
    w (Tuple.sort w 1)+2*w (Tuple.sort w 2)≤1 :=
  sortedWeight_noDoubleBoundary (s:=5) geo cod weights

end DimensionGrowth
