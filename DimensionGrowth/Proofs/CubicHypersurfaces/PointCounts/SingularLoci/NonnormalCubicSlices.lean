/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneCubicBaseSlices
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.DivisorialCubicSections
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-! Applying the ruled affine cubic estimate in the nonnormal branch of the count for nonnormal
cubics and cones with plane cubic base, once a finite choice of geometrically integral plane
sections is supplied. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem injective_extendedMatrix {k E : Type} [Field k] [Field E] [Algebra k E] {m n : ℕ}
    (L : Vec k m →ₗ[k] Vec k n) (inj : Function.Injective L) :
    Function.Injective (L.toMatrix'.map (algebraMap k E)).mulVecLin := by
  have cols : LinearIndependent k L.toMatrix'.col := Matrix.mulVec_injective_iff.mp (by
    intro x y eq
    exact inj (by simpa only [LinearMap.toMatrix'_mulVec] using eq))
  apply Matrix.mulVec_injective_iff.mpr
  exact (linearIndependent_algebraMap_comp_iff (S := E) (v := L.toMatrix'.col)).mpr cols

private theorem parallelSliceMap_injective {k : Type} [Field k] {m s : ℕ} {z : Vec k s} (nz : z ≠ 0) :
    Function.Injective (parallelSliceMap (m := m) z) := by
  obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := by by_contra! zero; exact nz (funext zero)
  intro v w eq
  funext i
  cases i using Fin.cases with
  | zero =>
    apply mul_right_cancel₀ hj
    simpa only [parallelSliceMap,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_right,Pi.smul_apply,smul_eq_mul]
      using congrFun eq (j.natAdd m)
  | succ i => simpa [parallelSliceMap,Fin.tail,Fin.append_left] using congrFun eq (i.castAdd s)

/-- The finite list is chosen before the geometrically integral cubic.
Both the original chart and the affine estimate are uniform in its coefficients. -/
theorem nonnormalCubic_of_ternarySections (affine : Claim.affineRuledCubic)
    (K : Type) [Field K] [NumberField K] (n : ℕ)
    (bounded : ∀ s : ℕ, n = 3+s → 2 ≤ n-2 → ∃ frames : Finset (Fin 3 → Vec ℤ (3+s)),
      ∀ F : Poly K (3+s), geoForm 3 F → singularCodim F 1 →
        ∃ A ∈ frames, let cols (i j) := (A i j : K)
          Function.Injective (ternaryFrameMap cols) ∧ geoForm 3 (restricted F cols)) :
    withEpsilon K n (fun F _ ↦ 2 ≤ n-2 ∧ singularCodim F 1) := by
  by_cases hn : 2 ≤ n-2
  swap
  · exact fun _ _ ↦ ⟨1,one_pos,fun _ _ _ _ h ↦ (hn h.1).elim⟩
  obtain ⟨s,rfl⟩ : ∃ s, n = 3+s := ⟨n-3,by omega⟩
  obtain ⟨frames,select⟩ := bounded s rfl hn
  apply ruledParallelSlices_count K affine s frames
  intro F B geo _ familyF
  obtain ⟨A,hA,inj,base⟩ := select F geo familyF.2
  refine ⟨A,hA,inj,base,?_⟩
  intro e completion z
  let P := linearPullback e.toLinearMap F
  let f := freezeTrailing z P
  let H := homogenized f 3
  let J := e.toLinearMap.comp (parallelSliceMap (m := 3) z)
  have hom := homogeneous_linearPullback e.toLinearMap geo.1
  have eq : H = linearPullback J F := by
    change homogenized (freezeTrailing z P) 3 = _
    rw [homogenized_parallelSlice hom]
    apply MvPolynomial.funext
    intro x
    simp only [eval_linearPullback]
    rfl
  by_cases zero : z = 0
  · left
    let tail : Vec K 4 →ₗ[K] Vec K 3 := LinearMap.pi fun i ↦ LinearMap.proj i.succ
    have factor : H = linearPullback tail (freezeTrailing (0 : Vec K s) P) := by
      rw [eq]
      apply MvPolynomial.funext
      intro x
      simp only [P,eval_linearPullback,eval_freezeTrailing]
      congr 1
      simp [J,parallelSliceMap,tail,zero]
      rfl
    change effective H < 4
    rw [factor]
    exact (effective_pullback_le ..).trans_lt (by decide)
  let ι := algebraMap K (Alg K)
  let L := (J.toMatrix'.map ι).mulVecLin
  have jinj : Function.Injective J := e.injective.comp (parallelSliceMap_injective zero)
  have linj : Function.Injective L := injective_extendedMatrix J jinj
  have extEq : geometric H = linearPullback L (geometric F) := by
    rw [eq]
    exact linearPullback_baseChange ι J F
  obtain ⟨d,dim,cd⟩ := familyF.2
  have large : 2 ≤ affineDim (singularCone (geometric H)) := extEq ▸
    divisorialSingular_sectionDimension (geo.1.map ι) dim (by omega) L linj
  have cubic : (geometric H).IsHomogeneous 3 := (homogenized_homogeneous f 3).map ι
  have top := completedTernarySlice_top F geo.1 (fun i j ↦ (A i j : K)) e completion z
  have boundary : linearPullback (cubicInfinity (Alg K)) (geometric H) =
      geometric (restricted F (fun i j ↦ (A i j : K))) := by
    change linearPullback _ (MvPolynomial.map ι (homogenized f 3)) = _
    rw [homogenized_map,homogenized_cubicBoundary,← boundary_map_homogeneousComponent]
    exact congrArg (MvPolynomial.map ι) top
  rcases cubicSurface_singularCurve cubic (cubic_irreducible_of_linearSection _ cubic (boundary ▸ base.2)) large
    with small | line
  · exact Or.inl (by change effective (MvPolynomial.map ι H) < 4 at small; rwa [effective_baseChange] at small)
  · exact Or.inr line

end DimensionGrowth
