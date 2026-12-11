/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootBinaryCoordinates
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootTensorFlag
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces

/-! The normalized tensor and the true section vertex on the very
same common-root coordinates that describe the singular planes. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- Two independent outputs rule out a vertex outside the tangential
span. Indeed such a vertex gives a common differential kernel on H/S. -/
theorem sharedRootBinaryOutput_vertex_of_odd {k : Type} [Field k] [Infinite k] [NeZero (2:k)] {n R : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k n)}
    (flag : normalFlag F A S H R) (width : finrank k S+2=finrank k H) (out : sharedRootBinaryOutput F S H) :
    sectionVertexSpace F H ≤ S ∧ finrank k (sectionVertexSpace F H)+2=finrank k S := by
  obtain ⟨P,two,_⟩ := out
  have size := P.rank_add_vertex
  have inside : sectionVertexSpace F H ≤ S := by
    intro v hv
    by_contra off
    have miss (w : Vec k n) (hw : w∈H) (s : Vec k n) (hs : s∈S) : w ⬝ᵥ hessian F s *ᵥ v=0 := by
      exact (hessian_doublePolar F w v s).trans (polar_vanishes_on_subspace (F:=polar F v) (U:=H) hv.2 hw _ (flag.2.1 hs))
    have bound := normalFlag_binaryKernel_vertexCodim_of_odd hom flag width hv.1 off miss
    omega
  rw [inf_eq_right.mpr inside] at size
  exact ⟨inside,by omega⟩

theorem sharedRootBinaryOutput_vertex {k : Type} [Field k] [CharZero k] {n R : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k n)}
    (flag : normalFlag F A S H R) (width : finrank k S+2=finrank k H) (out : sharedRootBinaryOutput F S H) :
    sectionVertexSpace F H ≤ S ∧ finrank k (sectionVertexSpace F H)+2=finrank k S :=
  sharedRootBinaryOutput_vertex_of_odd hom flag width out

/-- Keep the intermediate hyperplane defined by the chosen w. Scaling
the w² output by two converts evaluations of first polars to Hessians. -/
theorem sharedRootTensorFlag_of_coordinates_of_odd {k : Type} [Field k] [NeZero (2:k)] {n R : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k n)}
    (flag : normalFlag F A S H R) (inside : sectionVertexSpace F H ≤ S)
    (L V : Vec k n →ₗ[k] Vec k 2) (onto : Function.Surjective (L.comp H.subtype))
    (out : Function.Surjective (V.comp S.subtype)) (kerL : ∀ x : H, L x.val=0 ↔ x.val∈S)
    (kerV : ∀ s : S, V s.val=0 ↔ s.val∈sectionVertexSpace F H)
    (formula : ∀ (s : S) (x : H), eval x.val (polar F s.val)=V s.val 0*L x.val 0*L x.val 1+V s.val 1*(L x.val 1)^2) :
    let w := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 2 ↦ k) 1).comp L
    sharedRootTensorFlag F (sectionVertexSpace F H) S (H ⊓ w.ker) H := by
  intro w
  let D : Mat k 2 := !![1,0;0,2]
  have det : D.det≠0 := by simpa [D,Matrix.det_fin_two] using NeZero.ne (2:k)
  have inject : Function.Injective D.mulVecLin := Matrix.mulVec_injective_of_det_ne_zero det
  let u := D.mulVecLin.comp (V.comp S.subtype)
  have coords (s : S) : u s=![V s.val 0,2*V s.val 1] := by
    ext i; fin_cases i <;> simp [u,D,mulVec,dotProduct,Fin.sum_univ_two]
  refine ⟨inside,flag.2.1,inf_le_left,flag.2.2.1,L.comp H.subtype,u,onto,
    (LinearMap.injective_iff_surjective.mp inject).comp out,kerL,
    fun x ↦ (and_iff_right x.property).symm,?_,?_⟩
  · intro s
    exact (show D.mulVecLin (V s.val)=0 ↔ V s.val=0 from
      ⟨fun h ↦ inject (h.trans D.mulVecLin.map_zero.symm),fun h ↦ h ▸ D.mulVecLin.map_zero⟩).trans (kerV s)
  · intro s x y
    let Q := binarySymmetricEntries (sharedRootMatrix *ᵥ u s)
    have sym : Q.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have diag (v : Vec k n) (vh : v∈H) : v ⬝ᵥ hessian F s.val *ᵥ v=1*((L.toMatrix' *ᵥ v) ⬝ᵥ Q *ᵥ (L.toMatrix' *ᵥ v)) := by
      rw [L.toMatrix'_mulVec,one_mul]
      have d : v ⬝ᵥ hessian F s.val *ᵥ v=2*eval v (polar F s.val) := by
        rw [←cubicHessianMap_apply hom]
        exact (quadricHessian_spec (cubicPolar_homogeneous hom s.val)).2.2 v
      rw [d,formula s ⟨v,vh⟩]
      simp [Q,binarySymmetricEntries,sharedRootMatrix,coords,mulVec,dotProduct,Fin.sum_univ_two]
      ring
    change x.val ⬝ᵥ hessian F s.val *ᵥ y.val=L x.val ⬝ᵥ Q *ᵥ L y.val
    simpa only [L.toMatrix'_mulVec,one_mul] using polarize_restricted_quadratic (hessian F s.val)
      (hessian_isSymm ..) H L.toMatrix' Q sym 1 diag x.val x.property y.val y.property

theorem sharedRootTensorFlag_of_coordinates {k : Type} [Field k] [CharZero k] {n R : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k n)}
    (flag : normalFlag F A S H R) (inside : sectionVertexSpace F H ≤ S)
    (L V : Vec k n →ₗ[k] Vec k 2) (onto : Function.Surjective (L.comp H.subtype))
    (out : Function.Surjective (V.comp S.subtype)) (kerL : ∀ x : H, L x.val=0 ↔ x.val∈S)
    (kerV : ∀ s : S, V s.val=0 ↔ s.val∈sectionVertexSpace F H)
    (formula : ∀ (s : S) (x : H), eval x.val (polar F s.val)=V s.val 0*L x.val 0*L x.val 1+V s.val 1*(L x.val 1)^2) :
    let w := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 2 ↦ k) 1).comp L
    sharedRootTensorFlag F (sectionVertexSpace F H) S (H ⊓ w.ker) H :=
  sharedRootTensorFlag_of_coordinates_of_odd hom flag inside L V onto out kerL kerV formula

end DimensionGrowth
