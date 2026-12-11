/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRegularSingularRays
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularSingularRayTransform
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularNonconstantRows
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularSingularShifts
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! The singular nonzero normal centres in the six-variable regular-pencil count split, on the original
residue-field grid, into at most six distinct punctured rational directions. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.SixRegular
open SixRegularPencil
variable {k : Type} [Field k] [Fintype k]

/-- The distinct rational zeros of the determinant on the projective line. -/
def singularRays (P : Pencil k 6) : Finset (Point k 2) :=
  (hypersurface (pencilPolynomial P).det).toFinite.toFinset

theorem mem_singularRays (P : Pencil k 6) (γ : Point k 2) :
    γ ∈ singularRays P ↔ (P.matrix γ.rep).det = 0 :=
  P.mem_singularRays γ

/-- The degree-six point bound counts only rays over the ground field and counts
each repeated determinant root once. In particular the direction set may be empty. -/
theorem singularRays_card (P : Pencil k 6) (reg : P.regular) : (singularRays P).card ≤ 6 :=
  P.singularRays_card (by decide) reg

/-- Exact decomposition of the original masked and normalized transform into its
punctured singular rays. Both translated endpoint conditions are preserved termwise. -/
theorem singularPiece_eq_raySum (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8) :
    singularPiece ψ F P h w = ∑ γ ∈ singularRays P, rayPiece ψ F P γ.rep h w :=
  P.singularPiece_eq_raySum ψ F h w

/-- A parallel normal shift contributes zero on a singular ray: already the
first of the two retained endpoints would force transversality. -/
theorem singularRay_parallel_zero (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 6)
    (γ : Point k 2) (sing : γ ∈ singularRays P) (h w : Vec k 8)
    (parallel : γ.rep 0 * h 7 - γ.rep 1 * h 6 = 0) : rayPiece ψ F P γ.rep h w = 0 :=
  P.singularRay_parallel_zero ψ F γ sing h w parallel

/-- Uniform single-ray bounds pass to the full singular piece with a factor six.
Only transverse rational root directions require an estimate. -/
theorem singularPiece_norm_le (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 6) (reg : P.regular)
    (h w : Vec k 8) {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ γ ∈ singularRays P, γ.rep 0 * h 7 - γ.rep 1 * h 6 ≠ 0 →
      ‖rayPiece ψ F P γ.rep h w‖ ≤ C) : ‖singularPiece ψ F P h w‖ ≤ 6*C :=
  P.singularPiece_norm_le (by decide) ψ F reg h w hC bound

end DimensionGrowth.SixRegular
