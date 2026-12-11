/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveKernelVectors
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveKernelDescent
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveKernelDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap

/-! Five rank-eight Hessians suffice to recover the complete normal
kernel on a smooth plane conic, in every original dimension. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- Five specified points recover the common normal kernel whenever
their normalized free kernel vectors span the five free coordinates. -/
theorem planeConicKernelVector_kernelSpan {k : Type} [Field k] [CharZero k] {n : ℕ}
    (f : Poly k n) (g : f.IsHomogeneous 3) (A : Mat k 3) (sym : A.IsSymm) (G : Poly k 4) (cubic : G.IsHomogeneous 3)
    (L : Vec k n →ₗ[k] Vec k 5 × Vec k 4) (sur : Function.Surjective L)
    (form : ∀ y,eval y f=dot (L y).1 (planeConicFiveValues A (L y).2)+eval (L y).2 G)
    (U : Submodule k (Vec k n)) (normal : ∀ y,y∈U ↔ (L y).2=0)
    (x : Fin 5 → Vec k n) (z : Fin 5 → Vec k 3) (rank : ∀ i,(hessian f (x i)).rank=8)
    (coords : ∀ i,Fin.tail (L (x i)).2=(L (x i)).2 0 • z i)
    (span : Submodule.span k (Set.range (fun i ↦ planeConicKernelVector A (z i)))=⊤) :
    (⨆ i,(hessian f (x i)).mulVecLin.ker)=U := by
  classical
  obtain ⟨R,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  have lift (v) : L (R v)=v := DFunLike.congr_fun right v
  let W := R.comp (LinearMap.inl k (Vec k 5) (Vec k 4))
  let a := planeConicKernelVector A
  have free (v : Vec k 5) : L (W v)=(v,0) := lift _
  let S (i) := (hessian f (x i)).mulVecLin.ker
  have ker (i) : L.ker≤S i := by
    intro v hv
    have zero : L v=0 := hv
    have pol : polar f v=0 := by
      apply MvPolynomial.funext
      intro y
      rw [(planeConicFive_kernelPolar f g A G cubic L form v (zero ▸ rfl)).2,zero]
      simp [dot]
    change (hessian f (x i))*ᵥv=0
    rw [cubicHessian_mul_swap g,←cubicHessianMap_apply g]
    change (quadricHessian k n (polar f v))*ᵥ(x i)=0
    rw [pol,map_zero,zero_mulVec]
  have line (i) : W (a (z i))∈S i := by
    let v := W (a (z i))
    have pv (y) : eval y (polar f v)=quad A (Fin.tail (L y).2-(L y).2 0 • z i) := by
      rw [(planeConicFive_kernelPolar f g A G cubic L form v (congrArg Prod.snd (free _))).2,show L v=(_,0) from free _,planeConicKernelVector_value A sym]
    change (hessian f (x i))*ᵥv=0
    rw [cubicHessian_mul_swap g,←cubicHessianMap_apply g]
    apply (quadric_translate_iff _ (cubicPolar_homogeneous g v) (x i)).mp
    intro y
    rw [pv,pv,map_add]
    apply congrArg (quad A)
    change Fin.tail (L y).2+Fin.tail (L (x i)).2-((L y).2 0+(L (x i)).2 0) • z i=Fin.tail (L y).2-(L y).2 0 • z i
    rw [coords,add_smul]
    abel
  have slice (i) : S i=L.ker ⊔ k ∙ W (a (z i)) := by
    have off : W (a (z i))∉L.ker := by
      intro v
      have eq : L (W (a (z i)))=0 := v
      have bad := congrArg (fun b : Vec k 5 × Vec k 4 ↦ b.1 0) eq
      rw [free] at bad
      exact one_ne_zero bad
    apply (Submodule.eq_of_le_of_finrank_eq (sup_le (ker i) ((Submodule.span_singleton_le_iff_mem ..).mpr (line i))) ?_).symm
    rw [Submodule.finrank_sup_span_singleton off]
    have d := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_prod,finrank_fin_fun,finrank_fin_fun,finrank_fin_fun] at d
    have t := (hessian f (x i)).mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,finrank_fin_fun,rank] at t
    change 8+finrank k (S i)=n at t
    change finrank k L.ker+1=finrank k (S i)
    omega
  let V := ⨆ i,S i
  have sub : V≤U := by
    apply iSup_le
    intro i
    rw [slice]
    apply sup_le
    · exact fun y hy ↦ (normal y).mpr (congrArg Prod.snd (show L y=0 from hy))
    · exact (Submodule.span_singleton_le_iff_mem ..).mpr ((normal _).mpr (congrArg Prod.snd (free _)))
  apply le_antisymm sub
  intro y hy
  have wk : ⊤≤V.comap W := by
    rw [←span]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (le_iSup S i) (line i)
  have norm := (normal y).mp hy
  have diff : y-W (L y).1∈L.ker := by
    change L (y-W (L y).1)=0
    rw [map_sub,free,sub_eq_zero]
    exact Prod.ext rfl norm
  have inside := (ker 0).trans (le_iSup S 0) diff
  have lifted : W (L y).1∈V := wk Submodule.mem_top
  simpa using V.add_mem inside lifted

/-- On a smooth plane conic the complete normal kernel in the original
space is a sum of five geometric Hessian kernels of rank-eight points. -/
theorem planeConicFive_rankThree_fiveKernelWitnesses {K : Type} [Field K] [CharZero K] {n : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous 3) (shape : geomNormal F 4 5 fun M ↦ M.vanishesOnPlaneConic 3) :
    ∃ x : Fin 5 → Vec (Alg K) n,(∀ i,(hessian (geometric F) (x i)).rank=8) ∧
      (⨆ i,(hessian (geometric F) (x i)).mulVecLin.ker)=baseSpace (planeConicNormalKernel F) := by
  obtain ⟨A,G,L,sym,full,cubic,sur,form,_,_,_,_,_,_,_,normal,_⟩ :=
    planeConicFive_rankThree_canonicalKernelFrame F hom shape
  obtain ⟨H,_,cutH,_,high⟩ := planeConicFive_groundHyperplane F hom shape A G L sur form
  obtain ⟨z,span⟩ := planeConicKernelVector_five A sym full
  choose x hx using fun i ↦ sur (0,Fin.cons 1 (z i))
  have rank (i) : (hessian (geometric F) (x i)).rank=8 := high _ fun inside ↦ (one_ne_zero : (1:Alg K)≠0) (by simpa [hx] using (cutH _).mp inside)
  refine ⟨x,rank,planeConicKernelVector_kernelSpan _ (hom.map _) A sym G cubic L sur form _ normal x z rank ?_ span⟩
  intro i
  rw [hx]
  simp

end DimensionGrowth
