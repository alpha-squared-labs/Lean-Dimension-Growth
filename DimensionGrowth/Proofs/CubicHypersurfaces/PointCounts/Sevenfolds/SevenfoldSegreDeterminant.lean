/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSegreResidual
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The pure trilinear Segre cubic is the determinant on the hyperplane
whose bottom right entry is zero. The explicit matrix presentation is
surjective onto that hyperplane, including when the original cubic
has extra vertex coordinates. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

private def segreMatrix (k : Type) [Field k] : (Vec k 4×Vec k 4) →ₗ[k] Mat k 3 where
  toFun v := !![-v.1 3,v.1 2,v.2 0; v.1 1,-v.1 0,v.2 1; v.2 2,v.2 3,0]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' c x := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The exact rank-one determinant section attached to the trilinear
model with four independent matrix entries and two binary vectors. -/
theorem trilinearFour_determinantSection {F : Poly k n}
    (model : presents F (fun z : Vec k 4×Vec k 4 ↦ dot z.1 (segreFourValues z.2))) : determinantSection F 1 := by
  classical
  obtain ⟨L,onto,value⟩ := model
  let A : Mat k 3 := Matrix.single 2 2 1
  let e : Vec k 3 := Pi.single 2 1
  have read (x : Vec k 3) : A*ᵥx=x 2 • e := by
    funext i; fin_cases i <;> simp [A,e,Matrix.single,Matrix.mulVec,dotProduct]
  have range : A.mulVecLin.range=k ∙ e := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨x 2,(read x).symm⟩
    · apply Submodule.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      exact ⟨e,by change A*ᵥe=e; simpa only [e,Pi.single_eq_same,one_smul] using read e⟩
  have ne : e≠0 := fun z ↦ (one_ne_zero : (1:k)≠0) (by simpa [e] using congrFun z 2)
  have rank : A.rank=1 := by rw [←finrank_range_mulVecLin,range,finrank_span_singleton ne]
  have tr (H : Mat k 3) : (A*H).trace=H 2 2 := by simp [A,trace_single_mul]
  refine ⟨A,(segreMatrix k).comp L,rank,?_,fun x ↦ ?_⟩
  · ext H
    constructor
    · rintro ⟨x,rfl⟩
      change (A*segreMatrix k (L x)).trace=0
      rw [tr]; rfl
    · intro h
      have zero : H 2 2=0 := (tr H).symm.trans h
      let v : Vec k 4×Vec k 4 := (![-H 1 1,H 1 0,H 0 1,-H 0 0],![H 0 2,H 1 2,H 2 0,H 2 1])
      obtain ⟨x,hx⟩ := onto v
      refine ⟨x,?_⟩
      change segreMatrix k (L x)=H
      rw [hx]
      ext i j; fin_cases i <;> fin_cases j <;> simp [segreMatrix,v,zero]
  · rw [value]
    change dot (L x).1 (segreFourValues (L x).2)=(segreMatrix k (L x)).det
    simp [segreMatrix,segreFourValues,Matrix.det_fin_three,dot,Fin.sum_univ_four]
    ring

/-- The smooth-quadric alternative, once its equation has been put
into split coordinates, gives the exact arithmetic model used in the
rank-one determinant-section counting theorem. -/
theorem sevenfold_segre_determinantSection [IsAlgClosed k] [CharZero k] {F : Poly k n}
    (hom : F.IsHomogeneous 3) (on : ∀ x,eval x F=0 → (hessian F x).rank≤6)
    (M : NormalForms k 4 4) (model : M.hasModel F) (essential : ∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0)
    (segre : M.outputs 0*M.outputs 3=M.outputs 1*M.outputs 2) : determinantSection F 1 := by
  obtain ⟨N,presentation,normal⟩ := quaternaryNormal_standardSegreModel M model essential segre
  exact trilinearFour_determinantSection (normalModel_segreTrilinear hom on N presentation normal)

end DimensionGrowth
