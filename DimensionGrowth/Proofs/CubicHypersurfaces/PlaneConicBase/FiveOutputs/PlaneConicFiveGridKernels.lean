/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveKernelGrid
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveKernelWitnesses
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockOppositeHigh

/-! A fixed integer grid gives five actual ground-field Hessians whose
kernels together span the canonical normal kernel. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem hessianKernel_baseSpace {K : Type} [Field K] {n : ℕ} (F : Poly K n) (x : Vec K n) :
    baseSpace (hessian F x).mulVecLin.ker=
      (hessian (geometric F) (extendVec (algebraMap K (Alg K)) x)).mulVecLin.ker := by
  let ι := algebraMap K (Alg K)
  let A := hessian F x
  let B := hessian (geometric F) (extendVec ι x)
  have matrix : B=A.map ι := Matrix.ext fun i j ↦ hessianSamples_map ι F x i j
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    change B*ᵥ(ι ∘ y)=0
    rw [matrix]
    exact funext fun i ↦ (ι.map_mulVec A y i).symm.trans ((congrArg ι (congrFun (show A*ᵥy=0 from hy) i)).trans ι.map_zero)
  · rw [baseSpace_finrank]
    have u := A.mulVecLin.finrank_range_add_finrank_ker
    have v := B.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,finrank_fin_fun] at u v
    rw [show B.rank=A.rank from geometricHessian_rank F x] at v
    change finrank (Alg K) B.mulVecLin.ker≤finrank K A.mulVecLin.ker
    omega

/-- Five Hessians sampled on the original integer grid 0,1,2,3 have
rank eight, and the sum of their ground kernels is the canonical
codimension-four normal kernel. -/
theorem planeConicFive_rankThree_gridKernels {K : Type} [Field K] [CharZero K] {n : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous 3) (shape : geomNormal F 4 5 fun M ↦ M.vanishesOnPlaneConic 3) :
    ∃ g : Fin 5 → Fin n → Fin 4,
      (∀ i,(hessian F (fun j ↦ ((g i j).val:K))).rank=8) ∧
      (⨆ i,(hessian F (fun j ↦ ((g i j).val:K))).mulVecLin.ker)=planeConicNormalKernel F := by
  classical
  obtain ⟨A,G,L,sym,full,cubic,sur,form,_,_,_,_,_,_,_,normal,_⟩ :=
    planeConicFive_rankThree_canonicalKernelFrame F hom shape
  obtain ⟨H,_,cut,_,high⟩ := planeConicFive_groundHyperplane F hom shape A G L sur form
  let k := Alg K
  let ι := algebraMap K k
  let N := (LinearMap.snd k (Vec k 5) (Vec k 4)).comp L
  have onto : Function.Surjective N := fun t ↦ by obtain ⟨y,hy⟩ := sur (0,t); exact ⟨y,congrArg Prod.snd hy⟩
  obtain ⟨g,off,span⟩ := planeConicKernelVector_grid A sym full N onto
  let x (i : Fin 5) : Vec K n := fun j ↦ ((g i j).val:K)
  let y (i : Fin 5) : Vec k n := fun j ↦ ((g i j).val:k)
  let z (i : Fin 5) := ((L (y i)).2 0)⁻¹ • Fin.tail (L (y i)).2
  have ext (i) : extendVec ι (x i)=y i := by funext j; exact map_natCast ι _
  have rk (i) : (hessian (geometric F) (y i)).rank=8 := high _ (fun hy ↦ (off i) ((cut _).mp hy))
  have coords (i) : Fin.tail (L (y i)).2=(L (y i)).2 0 • z i := by
    have nz : (L (y i)).2 0≠0 := off i
    rw [show z i=_ from rfl,smul_smul,mul_inv_cancel₀ nz,one_smul]
  let U := planeConicNormalKernel F
  let S (i) := (hessian F (x i)).mulVecLin.ker
  let T (i) := (hessian (geometric F) (y i)).mulVecLin.ker
  have ker (i) : baseSpace (S i)=T i := (hessianKernel_baseSpace F (x i)).trans (by rw [ext])
  have join : (⨆ i,T i)=baseSpace U :=
    planeConicKernelVector_kernelSpan (geometric F) (hom.map ι) A sym G cubic L sur form _ normal y z rk coords span
  have descend {P Q : Submodule K (Vec K n)} (inc : baseSpace P≤baseSpace Q) : P≤Q := by
    intro w hw
    have h : extendVec ι w∈baseSpace Q := inc (Submodule.subset_span ⟨w,hw,rfl⟩)
    exact (show planeFieldPoints K (baseSpace Q)=Q from planeFieldPoints_extension Q) ▸ h
  refine ⟨g,fun i ↦ (geometricHessian_rank F (x i)).symm.trans (by rw [ext];exact rk i),le_antisymm ?_ ?_⟩
  · apply iSup_le
    intro i
    exact descend ((ker i) ▸ join ▸ le_iSup T i)
  · apply descend
    rw [←join]
    apply iSup_le
    intro i
    rw [←ker]
    exact Submodule.span_mono (Set.image_mono (le_iSup S i))

end DimensionGrowth
