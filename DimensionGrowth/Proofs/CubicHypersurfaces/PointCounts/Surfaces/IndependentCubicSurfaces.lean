/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.CubicSurfaceBounds
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.CubicSurfaceLineParameters
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.UniformProjectiveCurveCount
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.AuxiliaryCovers
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeProductDegree
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.LineCount

/-! The cubic surface bound over every fixed number field, using the proved degree-uniform curve
count in both the auxiliary sections and the height count for the rational lines contained in the
surface. -/

public noncomputable section
namespace DimensionGrowth

theorem projectiveCurvePointBounds_proved : ProjectiveCurvePointBounds := by
  intro K _ _ N _
  obtain ⟨C,one,curves⟩ := uniformProjectiveCurve_count K N
  exact ⟨C,zero_lt_one.trans_le one,fun I _ B prime degree big pos ↦ curves I B prime degree pos big⟩

/-- Every integral cubic surface in any fixed projective embedding has
O_{K,N}(B²) points of relative height at most B. -/
theorem cubicSurfaces_proved : Claim.cubicSurfaces := by
  apply cubicSurfaces_of_curves_and_lineParameters conjugateIntersection finiteProjection lineCount
    projectiveCurvePointBounds_proved surfaceAndConicCovers
  intro K _ _
  obtain ⟨H,pos,count⟩ := cubicSurface_lineParameterCount_of_curves projectiveCurvePointBounds_proved K
  exact ⟨H,pos,fun F hf _ ↦ count F hf.1 hf.irreducible⟩

/-- The original irreducible cubic equation in four homogeneous coordinates,
including the geometrically reducible case. -/
theorem cubicSurfaceHypersurface_count (K : Type) [Field K] [NumberField K] :
    ∃ C>(0:ℝ), ∀ F : Poly K 4, F.IsHomogeneous 3 → Irreducible F → ∀ B≥(2:ℝ),
      CardBound (atHeight (hypersurface F) B) (C*B^2) := by
  obtain ⟨C,pos,surfaces⟩ := cubicSurfaces_proved K 3
  refine ⟨C,pos,?_⟩
  intro F hom irr B big
  have bound := surfaces (Ideal.span {F}) 2 (projectiveIdeal_of_irreducibleForm hom irr (by decide))
    (hypersurface_dimDegree hom irr.ne_zero (by decide)) rfl B big
  simpa only [idealPoints_span_form,Nat.cast_ofNat,add_zero,Real.rpow_two] using bound

end DimensionGrowth
