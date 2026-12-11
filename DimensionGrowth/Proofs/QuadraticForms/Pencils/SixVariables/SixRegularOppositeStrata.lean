/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularOppositeHessian
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilDisplacementRankStrata
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularSpecializationFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeEndpoints
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeRows

/-! On the original shift space the Hessian rank-two locus costs five
conditions and the rank-four locus costs one. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixRegular
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)] {n : ℕ}

theorem opposite_codim {F : Poly k n} (hom : F.IsHomogeneous 3) (present : geoModel F) :
    codimAtLeast {h | (hessian F h).rank≤2} 5 ∧ codimAtLeast {h | (hessian F h).rank≤4} 1 := by
  obtain ⟨P,⟨R,sur,val⟩,minimum,reg⟩ := present
  exact P.displacementRankCodim (by decide) hom R sur val minimum reg

end DimensionGrowth.SixRegular
