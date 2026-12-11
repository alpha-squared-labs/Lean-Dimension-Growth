/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilTransverseRadical
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixPencilRadicalSpan
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator

/-! At a nonzero singular normal direction q the two translated endpoint
conditions exclude shifts parallel to q. On each transverse normal shift
the free-scale compatibility imposes the full radical dimension on d. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SixRegular
variable {k : Type} [Field k]

/-- One retained endpoint already forces the normal displacement to be
transverse to a nonzero singular direction. -/
theorem transverse_of_regularEndpoint (P : Pencil k 6) (q p : Vec k 2) (nq : q≠0)
    (singular : (P.matrix q).det=0) {s a : k} (openEnd : (P.matrix (s • q+a • p)).det≠0) :
    q 0*p 1-q 1*p 0≠0 :=
  P.transverse_of_regularEndpoint q p nq singular openEnd

/-- The radical of a member and the kernel of an independent member of a
regular pencil intersect trivially, over the field of the two directions. -/
theorem transverseRadical_injective (P : Pencil k 6) (reg : P.regular) (q p : Vec k 2)
    (apart : q 0*p 1-q 1*p 0≠0) :
    Function.Injective ((P.matrix p).mulVecLin.domRestrict (P.matrix q).mulVecLin.ker) :=
  P.transverseRadical_injective reg q p apart

/-- The actual displacement twist vanishes on the radical only in an affine
set of dimension at most the tangent rank, for each transverse p. -/
theorem freeRayDisplacement_dimension [Infinite k] [NeZero (2:k)] (P : Pencil k 6) (reg : P.regular)
    (q p : Vec k 2) (apart : q 0*p 1-q 1*p 0≠0) :
    dimAtMost {d : Vec k 6 | ∀ w, (P.matrix q) *ᵥ w=0 →
      dot ((2:k) • ((P.matrix p) *ᵥ d)+(fun i ↦ eval p (P.b i))) w=0} (P.matrix q).rank :=
  P.freeRayDisplacement_dimension reg q p apart

end DimensionGrowth.SixRegular
