/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilSmallRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilSevenMiddle
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilSharp

/-! The two remaining regular-centre estimates in the count for large regular binary pencils are on the
vertex-free residue space. Here they are passed back to the projective count. -/
public noncomputable section
namespace DimensionGrowth.RegularPencil

/-- Width seven uses the strict middle-height reduction and the sevenfold base.
All larger widths give the sharp bound in the original height. -/
theorem largeRegularPencil_of_smallRows (poles : Claim.pencilRows) (seven : Claim.cubicSevenfolds)
    (sevenRows : effectiveNonoppositeRows 7) (eightRows : effectiveNonoppositeRows 8) :
    Claim.largeRegularPencil := by
  apply (largeRegularPencil_iff_originalRanges seven).mpr
  refine ⟨ordinaryRegularNineMiddle_of_nonopposite sevenRows,?_⟩
  intro K _ _ n
  apply sharp_widths
  intro m wide
  apply sharp_of_nonopposite m wide _ K n
  by_cases eq : m = 8
  · exact eq ▸ eightRows
  · exact Pencil.nonoppositeRows_of_nine poles m (by omega)

/-- It suffices to bound the fixed scalar pairs off codimension one and two at
widths seven and eight respectively, and the normalized width-seven average
at the remaining frequencies. Constants in these inputs precede the field. -/
theorem largeRegularPencil_of_smallPairs (poles : Claim.pencilRows) (seven : Claim.cubicSevenfolds)
    (projection : Claim.projectScalarStrata)
    (lowSeven : Pencil.smallPairExceptional 7 1 (9/2)) (average : Pencil.sevenRegularAverage)
    (lowEight : Pencil.smallPairExceptional 8 2 (11/2)) : Claim.largeRegularPencil :=
  largeRegularPencil_of_smallRows poles seven (Pencil.nonoppositeRows_seven projection poles lowSeven average)
    (Pencil.nonoppositeRows_eight projection poles lowEight)

end DimensionGrowth.RegularPencil
