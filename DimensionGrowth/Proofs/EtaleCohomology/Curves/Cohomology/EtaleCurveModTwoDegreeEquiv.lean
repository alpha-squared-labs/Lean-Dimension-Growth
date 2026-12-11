/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveOrdinaryDivision
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurvePunctureDivision
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactPointClasses

/-! The ordinary degree induces the mod-two compact trace on every
smooth proper geometric curve, with any finite set of punctures. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace DimensionGrowth.EtaleCompactSections

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2 : k)]
  {C U : Scheme.{0}} [IsIntegral C] (f : C ⟶ Spec (.of k))
  [IsProper f] [SmoothOfRelativeDimension 1 f] (dim : topologicalKrullDim C = 1)

include f dim in
/-- The complement of any one closed point has vanishing ordinary
second étale cohomology with constant binary coefficients. -/
theorem geometricCurve_puncture_H2_zero (o : closedPoints C) :
    Subsingleton (Sheaf.H.{0} (constantModTwoAbelian (curvePuncture o)) 2) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian C := {}
  exact (puncture_H2_iff_degreeZeroDivision f dim o).mpr (geometricCurve_ordinaryDegreeZeroDivision f dim)

variable (j : U ⟶ C) [IsOpenImmersion j] [Finite {x : C // x ∉ Set.range j}]

/-- The intrinsic compact degree is an isomorphism. Its value on a divisor
class is its total degree modulo two by `properCompactModTwoDegree_chern`. -/
def geometricCurve_compactDegreeEquiv :
    compactCohomology j (constantModTwoModule U) 2 ≃+ ZMod 2 := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian C := {}
  refine AddEquiv.ofBijective (properCompactModTwoDegree f dim j)
    ⟨?_,properCompactModTwoDegree_surjective f dim j⟩
  obtain ⟨o,_,closed⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := C))
  have van := geometricCurve_puncture_H2_zero f dim ⟨o,closed⟩
  exact (properCompactDegree_injective_iff f dim j ⟨o,closed⟩).mpr van

end DimensionGrowth.EtaleCompactSections
