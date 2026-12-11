/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicProjection
public import DimensionGrowth.Proofs.Algebra.Polynomials.DegreeTwoCurvePlane
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodCubicSurface

/-! The degree-two case of the auxiliary cover in the cubic fourfold count. The bounded birational
projection is used only on a geometrically integral curve. Because its rational plane is defined
by a linear equation in the ideal, the projected quadratic equation pulls back to the entire
original conic. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- A degree-two integral curve with rank-three rational span in projective
three-space is a smooth plane conic over its field of definition. The
normalized Chow equation uses the original six Plücker coordinates. -/
theorem rankThreeDegreeTwoCurve_isConic (proj : Claim.finiteProjection)
    {K : Type} [Field K] [NumberField K] (I : Ideal (Poly K 4)) (prime : IsProjectiveIdeal I)
    (degree : DimDegree I 1 2) (rank : finrank K (Submodule.span K (Projectivization.rep '' idealPoints I)) = 3) :
    smoothConic (K := K) (zeroLocus (Alg K) I) ∧ ∃ Ψ : Poly K 6, chowConic (zeroLocus (Alg K) I) Ψ := by
  let E := Alg K
  let ι := algebraMap K E
  let S := zeroLocus E I
  have geom := degreeTwoCurve_geometricallyPrime I prime degree rank.ge
  obtain ⟨h,chooseMap⟩ := proj 3 2 (by decide)
  obtain ⟨_,_,chooseEq⟩ := chooseMap K
  obtain ⟨A,G,_,g,geometry,_⟩ := chooseEq I 1 prime geom degree
  obtain ⟨y,ny,hy⟩ := degreeTwoCurve_planeEquation I prime degree rank
  let L := (A.map (Int.castRingHom K)).mulVecLin
  let M := (A.map (Int.castRingHom E)).mulVecLin
  let Q := linearPullback L G
  have base : geometric Q = linearPullback M (geometric G) := by
    change MvPolynomial.map ι (linearPullback L G) = _
    rw [linearPullback_baseChange]
    have mat : L.toMatrix'.map ι = A.map (Int.castRingHom E) := by ext i j; simp [L]
    rw [mat]
    rfl
  have yne : ι ∘ y ≠ 0 := fun eq ↦ ny (funext fun i ↦ ι.injective ((congrFun eq i).trans ι.map_zero.symm))
  have plane (z) (hz : z ∈ S) : dot (ι ∘ y) z = 0 := by
    have ev : aeval z (linForm y) = 0 := hz _ hy
    simpa [linForm,dot,ι,E] using ev
  have image : M '' S = {p | eval p (geometric G) = 0} := geometry.2.1
  obtain ⟨eq, proper, smooth⟩ := projectedPlaneConic_geometry S (ι ∘ y) yne M (geometric G) (g.1.map ι) g.2 plane image
  rw [← base] at eq proper smooth
  have hom : Q.IsHomogeneous 2 := homogeneous_linearPullback L g.1
  refine ⟨⟨y,Q,ny,hom,eq,smooth⟩,?_⟩
  obtain ⟨Ψ,form⟩ := planeQuadric_chow y Q hom ny proper
  refine ⟨Ψ,?_⟩
  change chowConic S Ψ
  rw [eq]
  exact form

theorem cubicSurfaceConicGeometry_of_projection (proj : Claim.finiteProjection) : cubicSurfaceConicGeometry := by
  intro K _ _ F _ I prime degree mem rank
  obtain ⟨smooth,Ψ,chow⟩ := rankThreeDegreeTwoCurve_isConic proj I prime degree rank
  refine Or.inr ⟨zeroLocus (Alg K) I,Ψ,smooth,chow,?_,?_⟩
  · intro z hz
    simpa only [geometric,eval_map,aeval_def] using hz F mem
  · intro q h g hg
    let ι := algebraMap K (Alg K)
    have eq : eval₂Hom (RingHom.id K) q.rep g = 0 := h.1 g hg
    have lift := congrArg ι eq
    rw [map_eval₂Hom,RingHom.comp_id,map_zero] at lift
    exact lift

end DimensionGrowth
