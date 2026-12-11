/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SmoothSurfaceLineCharts
public import DimensionGrowth.Statements.Reductions
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! An irreducible ruled cubic surface with only isolated projective
singularities is a cone. Lines meeting a singular point lie in its proper
polar cut unless it is a vertex. All other lines are isolated. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

/-- A finite union of projective lines has affine cone of dimension at most two. The ruling
condition requires the union to have affine dimension at least three. -/
theorem nonruled_of_finite_surfaceLines {k : Type} [Field k] [Infinite k] (F : Poly k 4)
    (finite : (surfaceLines F).Finite) : ¬ruled F := by
  classical
  let _ := finite.fintype
  let e := Fintype.equivFin (surfaceLines F)
  let U (i : Fin (Fintype.card (surfaceLines F))) := ((e.symm i).val : Set (Vec k 4))
  have dim (i) : dimAtMost (U i) 2 := by
    apply dimAtMost_of_affineDim_le (d := 2)
    change affineDim ((e.symm i).val : Set (Vec k 4)) ≤ _
    rw [subspace_affineDim, (e.symm i).property.1]
  let S := {x : Vec k 4 | ∃ W : Submodule k (Vec k 4), finrank k W = 2 ∧ x ∈ W ∧ ∀ y ∈ W, eval y F = 0}
  have sub : S ⊆ ⋃ i, U i := by
    rintro x ⟨W,rank,hx,van⟩
    let w : surfaceLines F := ⟨W,rank,van⟩
    exact Set.mem_iUnion.mpr ⟨e w,by simpa [U] using (show x ∈ w.val from hx)⟩
  have le := affineDim_le_of_dimAtMost (dimAtMost_subset sub (dimAtMost_iUnion_fin U dim))
  exact fun h ↦ (by decide : ¬(3 : WithBot ℕ∞) ≤ 2) ((show 3 ≤ affineDim S from h).trans le)

/-- The isolated singularities have finitely many normalized chart
representatives. At a nonvertex representative the proper polar curve
contains at most six lines. -/
theorem cubicSurface_lines_through_singular_finite {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (F : Poly k 4) (hom : F.IsHomogeneous 3) (irr : Irreducible F) (rank : 4 ≤ effective F)
    (dim : affineDim (singularCone F) ≤ 1) :
    {U ∈ surfaceLines F | ∃ x ∈ U, x ∈ singularCone F ∧ x ≠ 0}.Finite := by
  let D := Fintype.linearCombination k (fun i ↦ pderiv i F)
  have dk : effective F + finrank k (LinearMap.ker D) = 4 := (vertex_kernel_rank F).2
  have bot : LinearMap.ker D = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have nonvertex (x : Vec k 4) (nx : x ≠ 0) : polar F x ≠ 0 := by
    intro zero
    have hx : x ∈ LinearMap.ker D := (show x ∈ vertex F from zero)
    rw [bot] at hx
    exact nx hx
  let S := singularCone F
  have cone (a : k) (x) (hx : x ∈ S) : a • x ∈ S :=
    ⟨hom.eval_smul a x |>.trans (by rw [hx.1,mul_zero]), fun i ↦
      (hom.pderiv (i := i)).eval_smul a x |>.trans (by rw [hx.2 i,mul_zero])⟩
  let chart (j : Fin 4) := {x ∈ S | x j = 1}
  have finite (j) : (chart j).Finite := finiteChart_of_dimAtMost_one S
    (dimAtMost_of_affineDim_le (d := 1) _ dim) cone j
  let lines (x : Vec k 4) := {U ∈ surfaceLines F | x ∈ U}
  have each (j : Fin 4) (x : chart j) : (lines x.val).Finite := by
    have nx : x.val ≠ 0 := fun zero ↦ zero_ne_one (show (0:k) = 1 by simpa [zero] using x.property.2)
    exact (cubicLinearSpaces_through_nonvertex (d := 1) hom irr x.val (nonvertex x nx)).1.subset
      (fun U h ↦ ⟨h.1.1,h.2,h.1.2⟩)
  let all (j) := ⋃ x : chart j, lines x.val
  have allfinite (j) : (all j).Finite := by
    let _ := (finite j).fintype
    exact Set.finite_iUnion (each j)
  apply (Set.finite_iUnion allfinite).subset
  rintro U ⟨line,x,hx,sing,nx⟩
  obtain ⟨j,nj⟩ : ∃ j, x j ≠ 0 := by by_contra! none; exact nx (funext none)
  let y := (x j)⁻¹ • x
  have chartY : y ∈ chart j := ⟨cone _ _ sing,inv_mul_cancel₀ nj⟩
  exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨⟨y,chartY⟩,line,U.smul_mem _ hx⟩⟩

/-- The geometric input `Claim.ruledSurfaceGeometry`, including a cubic with no singular
projective points. -/
theorem ruledSurfaceGeometry : Claim.ruledSurfaceGeometry := by
  classical
  intro k _ _ _ F hom irr dim ruled
  by_contra! rank
  have singular := cubicSurface_lines_through_singular_finite F hom irr rank dim
  have smooth := cubicSurface_smoothLines_finite F hom
  apply nonruled_of_finite_surfaceLines F (_ : (surfaceLines F).Finite) ruled
  apply (singular.union smooth).subset
  intro U line
  by_cases meets : ∃ x ∈ U, x ∈ singularCone F ∧ x ≠ 0
  · exact Or.inl ⟨line,meets⟩
  · exact Or.inr ⟨line,fun x hx hs ↦ by by_contra nx; exact meets ⟨x,hx,hs,nx⟩⟩

end DimensionGrowth
