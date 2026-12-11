/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineKernelGrid
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveGridKernels
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite

/-! The free space of the smaller-image model is the sum of five
ground-field Hessian kernels. The witnesses lie in a fixed original
grid, independently of the geometric normal frame and residual. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.FiveSingleLine

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

private theorem selectFive {k : Type} [Field k] {I : Type} (V : I → Vec k 5)
    (spans : Submodule.span k (Set.range V)=⊤) :
    ∃ u : Fin 5 → I,Submodule.span k (Set.range (V ∘ u))=⊤ := by
  classical
  obtain ⟨ι,u,_,span,ind⟩ := exists_linearIndependent' k V
  let : Finite ι := ind.finite
  let := Fintype.ofFinite ι
  have card := finrank_span_eq_card ind
  rw [span,spans,finrank_top,finrank_fin_fun] at card
  let e := (Fintype.equivFinOfCardEq card.symm).symm
  refine ⟨u ∘ e,?_⟩
  have eq : Set.range (V ∘ u ∘ e)=Set.range (V ∘ u) := by
    ext y
    exact ⟨fun ⟨i,h⟩ ↦ ⟨e i,h⟩,fun ⟨i,h⟩ ↦ ⟨e.symm i,by simpa [Function.comp_def] using h⟩⟩
  rw [eq,span,spans]

/-- Five original grid points of rank seven suffice. Their ground Hessian
kernels recover the free space of any given geometric presentation. -/
theorem freeSpace_grid (F : Poly K n) (hom : F.IsHomogeneous 3) (G : Poly (Alg K) 4)
    (cubic : G.IsHomogeneous 3) (smooth : Pi.single 0 1∉singularCone G)
    (L : Vec (Alg K) n →ₗ[Alg K] Vec (Alg K) 5 × Vec (Alg K) 4) (sur : Function.Surjective L)
    (form : ∀ y,eval y (geometric F)=dot (L y).1 (ternarySquareCentreMap (Fin.tail (L y).2))+eval (L y).2 G) :
    ∃ g : Fin 5 → Fin n → Fin 10,
      let x (i : Fin 5) : Vec K n := fun j ↦ ((g i j).val:K)
      (∀ i,(hessian F (x i)).rank=7) ∧
      ∀ v,v∈baseSpace (⨆ i,(hessian F (x i)).mulVecLin.ker) ↔ (L v).2=0 := by
  classical
  let k := Alg K
  let ι := algebraMap K k
  let f := geometric F
  have geometricHom : f.IsHomogeneous 3 := hom.map _
  let N := (LinearMap.snd k (Vec k 5) (Vec k 4)).comp L
  let tail := (LinearMap.funLeft k k (@Fin.succ 3)).comp N
  have onto : Function.Surjective tail := by
    intro z
    obtain ⟨v,hv⟩ := sur (0,Fin.cons 0 z)
    refine ⟨v,?_⟩
    change Fin.tail (L v).2=z
    rw [hv,Fin.tail_cons]
  let point (g : Fin n → Fin 10) : Vec k n := fun j ↦ (g j).val
  let I := {g : Fin n → Fin 10 // 7≤(hessian f (point g)).rank}
  let V (i : I × Bool) := kernelCoefficients i.2 (tail (point i.1.val))
  have full := kernelCoefficients_grid tail onto f geometricHom (fiveSingleLineRadicalModel_sevenHessian geometricHom ⟨G,cubic,smooth,L,sur,form⟩)
  obtain ⟨u,span⟩ := selectFive V full
  let g (i : Fin 5) := (u i).1.val
  let x (i : Fin 5) : Vec K n := fun j ↦ ((g i j).val:K)
  let y (i : Fin 5) := point (g i)
  let H (i : Fin 5) := (hessian F (x i)).mulVecLin.ker
  let D (i : Fin 5) := (hessian f (y i)).mulVecLin.ker
  let S := ⨆ i,H i
  let T := baseSpace S
  have liftPoint (i) : extendVec ι (x i)=y i := funext fun j ↦ map_natCast ι _
  have compare (i) : baseSpace (H i)=D i := (hessianKernel_baseSpace F (x i)).trans (by rw [liftPoint i])
  have incl (i) : D i≤T := by
    rw [←compare]
    exact Submodule.span_mono (Set.image_mono (le_iSup H i))
  have rank (i) : (hessian f (y i)).rank=7 ∧ ∀ v∈D i,(L v).2=0 :=
    highKernel_le_free geometricHom cubic L sur form _ (u i).1.property
  refine ⟨g,fun i ↦ (geometricHessian_rank F (x i)).symm.trans (by rw [liftPoint i];exact (rank i).1),?_⟩
  intro v
  constructor
  · intro hv
    have sub : S≤planeFieldPoints K N.ker := by
      apply iSup_le
      intro i h hh
      have extend : extendVec ι h∈baseSpace (H i) := Submodule.subset_span ⟨h,hh,rfl⟩
      exact (rank i).2 _ (compare i ▸ extend)
    have all : T≤N.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨h,hh,rfl⟩
      exact sub hh
    exact all hv
  intro zero
  obtain ⟨R,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  let W := R.comp (LinearMap.inl k (Vec k 5) (Vec k 4))
  have read (a : Vec k 5) : L (W a)=(a,0) := DFunLike.congr_fun right (a,0)
  have lifted : ⊤≤T.comap W := by
    rw [←span]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let a := V (u i)
    apply incl i
    apply freeHessianKernel geometricHom cubic L form (congrArg Prod.snd (read a)) (y i)
    rw [read]
    exact kernelCoefficients_gradient ..
  have diff : L (v-W (L v).1)=0 := by
    rw [map_sub,read,sub_eq_zero]
    exact Prod.ext rfl zero
  have endPoint : v-W (L v).1∈D 0 :=
    freeHessianKernel geometricHom cubic L form (congrArg Prod.snd diff) (y 0) (by rw [diff];exact map_zero _)
  have within : W (L v).1∈T := lifted Submodule.mem_top
  exact (show (v-W (L v).1)+W (L v).1=v from sub_add_cancel ..) ▸ T.add_mem (incl 0 endPoint) within

theorem freeSpace_descent (F : Poly K n) (hom : F.IsHomogeneous 3) (G : Poly (Alg K) 4)
    (cubic : G.IsHomogeneous 3) (smooth : Pi.single 0 1∉singularCone G)
    (L : Vec (Alg K) n →ₗ[Alg K] Vec (Alg K) 5 × Vec (Alg K) 4) (sur : Function.Surjective L)
    (form : ∀ y,eval y (geometric F)=dot (L y).1 (ternarySquareCentreMap (Fin.tail (L y).2))+eval (L y).2 G) :
    ∃ S : Submodule K (Vec K n),∀ v,v∈baseSpace S ↔ (L v).2=0 := by
  obtain ⟨g,_,cut⟩ := freeSpace_grid F hom G cubic smooth L sur form
  exact ⟨_,cut⟩

end DimensionGrowth.FiveSingleLine
