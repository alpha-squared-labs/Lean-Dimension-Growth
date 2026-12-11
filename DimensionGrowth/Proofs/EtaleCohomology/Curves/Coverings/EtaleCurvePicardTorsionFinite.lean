/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Divisors.EtaleCurveOrderedDoubleGraph
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Divisors.EtaleCurvePrincipalTuples
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteBoundaryFirst

/-! Finite geometric Picard two-torsion and ordinary and compactly supported
first cohomology of the corresponding binary constant sheaf. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace DimensionGrowth.EtaleCompactSections
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] {C : Scheme.{0}} [IsIntegral C]
  (f : C ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 1 f] (dim : topologicalKrullDim C = 1)

include f dim in
/-- The kernel of multiplication by two on the actual small étale Picard group
of a smooth proper integral geometric curve in characteristic different from two. -/
theorem geometricCurve_picardTwoTorsion_finite :
    Finite (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits C) 1) 2).ker := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian C := {}
  obtain ⟨x,_,closed⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := C))
  let o : closedPoints C := ⟨x,closed⟩
  let reg (x : closedPoints C) := smoothCartier_closedPointDVR f x.val x.property
  let := (EtaleField.functionFieldConstants f).toAlgebra
  obtain ⟨U⟩ := geometricCurve_puncturedAffineChart f dim reg o
  obtain ⟨n,π,onto⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp U.finiteType
  obtain ⟨M,criterion⟩ := U.picardTwoTorsion_of_orderedGraph π dim f onto
  exact criterion (U.orderedDoubleGraph_complexity f dim rfl π onto M)

include f dim in
theorem geometricCurve_modTwoFirst_finite :
    Finite (Sheaf.H.{0} (constantModTwoAbelian C) 1) :=
  (properModTwoFirstPicardTorsion C f).toEquiv.finite_iff.mpr (geometricCurve_picardTwoTorsion_finite f dim)

variable {U : Scheme.{0}} (j : U ⟶ C) [IsOpenImmersion j] [Finite {x : C // x ∉ Set.range j}]

include f dim in
theorem geometricCurve_compactModTwoFirst_finite :
    Finite (compactCohomology j (constantModTwoModule U) 1) :=
  (compactFirst_finite_iff_picardTwoTorsion j f).mpr (geometricCurve_picardTwoTorsion_finite f dim)

end DimensionGrowth.EtaleCompactSections
