/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilGramDeterminant
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryQuotientFieldModel
import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.MovingPencilPolarWeights
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres

/-! Simultaneous coordinates for the tangential quotient and its
actual radical. Their kernel identities persist after extension of
the field. No height bound on the tangent lifts is needed. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n b : ℕ}

structure PencilRadicalFrame (S A : Submodule k (Vec k n)) (b : ℕ) where
  W : Matrix (Fin 2) (Fin n) k
  B : Matrix (Fin b) (Fin n) k
  J : Matrix (Fin n) (Fin b) k
  normals : Function.Surjective W.mulVec
  quotient : Function.Surjective (fromRows W B).mulVec
  tangent : W.mulVecLin.ker=S
  radical : (fromRows W B).mulVecLin.ker=A
  tangentLifts : W*J=0
  rightInverse : B*J=1

theorem pencilRadicalFrame_exists (S A : Submodule k (Vec k n)) (sub : A≤S)
    (sd : finrank k S+2=n) (ad : finrank k A+b=finrank k S) : Nonempty (PencilRadicalFrame S A b) := by
  have dim := S.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at dim
  let E := (finBasisOfFinrankEq k (Vec k n ⧸ S) (show finrank k (Vec k n ⧸ S)=2 by omega)).equivFun
  let L := E.toLinearMap.comp S.mkQ
  let W := L.toMatrix'
  have onto : Function.Surjective W.mulVec := fun y ↦ by
    obtain ⟨x,hx⟩ := E.surjective.comp S.mkQ_surjective y
    exact ⟨x,(L.toMatrix'_mulVec x).trans hx⟩
  have tangent (x : Vec k n) : W *ᵥ x=0 ↔ x∈S := by
    rw [show W *ᵥ x=E (S.mkQ x) from L.toMatrix'_mulVec x,E.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero S
  let D := A.comap S.subtype
  have dd : finrank k D=finrank k A := (Submodule.comapSubtypeEquivOfLe sub).finrank_eq
  have dims := D.finrank_quotient_add_finrank
  let T := (finBasisOfFinrankEq k (S ⧸ D) (show finrank k (S ⧸ D)=b by omega)).equivFun
  let f := T.toLinearMap.comp D.mkQ
  have ft : Function.Surjective f := T.surjective.comp D.mkQ_surjective
  obtain ⟨B,z,extB,lifts⟩ := quotientMap_frameData f ft
  let J : Matrix (Fin n) (Fin b) k := Matrix.of (fun i j ↦ z j i)
  have test (x : Vec k n) (hx : x∈S) : B *ᵥ x=0 ↔ x∈A := by
    rw [extB ⟨x,hx⟩]
    change T (D.mkQ _) = 0 ↔ _
    rw [T.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero D
  refine ⟨⟨W,B,J,onto,?_,Submodule.ext (fun x ↦ tangent x),?_,?_,?_⟩⟩
  · intro t
    obtain ⟨v,hv⟩ := onto (t ∘ Sum.inl)
    obtain ⟨x,hx⟩ := ft ((t ∘ Sum.inr)-B *ᵥ v)
    refine ⟨v+x.val,?_⟩
    rw [fromRows_mulVec,mulVec_add,mulVec_add,(tangent _).mpr x.property,hv,add_zero,extB x,hx,add_sub_cancel]
    exact funext (fun j ↦ by cases j <;> rfl)
  · ext x
    change (fromRows W B) *ᵥ x=0 ↔ x∈A
    rw [fromRows_mulVec]
    constructor
    · intro h
      exact (test x ((tangent x).mp (funext fun i ↦ congrFun h (.inl i)))).mp (funext fun i ↦ congrFun h (.inr i))
    · intro h
      rw [(tangent x).mpr (sub h),(test x (sub h)).mpr h]
      exact funext (fun i ↦ by cases i <;> rfl)
  · ext i j
    exact congrFun ((tangent _).mpr (lifts j).1) i
  · ext i j
    change (B *ᵥ z j) i=(1 : Mat k b) i j
    rw [(lifts j).2]
    simp [Pi.single_apply,Matrix.one_apply]

/-- A full system of rational rows cuts out the scalar extension of
its kernel. The target index can be the disjoint union of two blocks. -/
theorem fullMatrix_baseSpace_kernel {α : Type} [Fintype α] [DecidableEq α]
    (P : Matrix α (Fin n) k) (sur : Function.Surjective P.mulVec) :
    baseSpace P.mulVecLin.ker=(P.map (algebraMap k (Alg k))).mulVecLin.ker := by
  let ι := algebraMap k (Alg k)
  have onto : Function.Surjective (P.map ι).mulVec := by
    obtain ⟨T,inv⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp sur
    exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨T.map ι,by rw [←Matrix.map_mul,inv,Matrix.map_one _ ι.map_zero ι.map_one]⟩
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change (P.map ι) *ᵥ (ι ∘ x)=0
    ext i
    exact (ι.map_mulVec P x i).symm.trans ((congrArg ι (congrFun (show P *ᵥ x=0 from hx) i)).trans ι.map_zero)
  · rw [baseSpace_finrank]
    have d := P.mulVecLin.finrank_range_add_finrank_ker
    have e := (P.map ι).mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_pi,finrank_fin_fun] at d
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_pi,finrank_fin_fun] at e
    change finrank (Alg k) (P.map ι).mulVecLin.ker≤finrank k P.mulVecLin.ker
    change Fintype.card α+finrank k P.mulVecLin.ker=n at d
    change Fintype.card α+finrank (Alg k) (P.map ι).mulVecLin.ker=n at e
    omega

namespace PencilRadicalFrame

def geometricFrame {S A : Submodule k (Vec k n)} (E : PencilRadicalFrame S A b) :
    PencilRadicalFrame (baseSpace S) (baseSpace A) b := by
  let ι := algebraMap k (Alg k)
  have sur {α : Type} [Fintype α] [DecidableEq α] (P : Matrix α (Fin n) k) (h : Function.Surjective P.mulVec) :
      Function.Surjective (P.map ι).mulVec := by
    obtain ⟨V,hV⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
    exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨V.map ι,by rw [←Matrix.map_mul,hV,Matrix.map_one _ ι.map_zero ι.map_one]⟩
  let P := fromRows E.W E.B
  have rows : fromRows (E.W.map ι) (E.B.map ι)=P.map ι := by
    ext (i|i) j <;> rfl
  refine ⟨E.W.map ι,E.B.map ι,E.J.map ι,sur E.W E.normals,rows ▸ sur P E.quotient,?_,?_,?_,?_⟩
  · rw [←fullMatrix_baseSpace_kernel E.W E.normals,E.tangent]
  · rw [rows,←fullMatrix_baseSpace_kernel P E.quotient,E.radical]
  · rw [←Matrix.map_mul,E.tangentLifts,Matrix.map_zero _ ι.map_zero]
  · rw [←Matrix.map_mul,E.rightInverse,Matrix.map_one _ ι.map_zero ι.map_one]

theorem lifted_mem {S A : Submodule k (Vec k n)} (E : PencilRadicalFrame S A b) (z : Vec k b) :
    E.J *ᵥ z∈S := E.tangent.le (show E.W *ᵥ (E.J *ᵥ z)=0 by rw [mulVec_mulVec,E.tangentLifts,zero_mulVec])

theorem lift_section {S A : Submodule k (Vec k n)} (E : PencilRadicalFrame S A b) (z : Vec k b) :
    E.B *ᵥ (E.J *ᵥ z)=z := by rw [mulVec_mulVec,E.rightInverse,one_mulVec]

theorem lift_difference {S A : Submodule k (Vec k n)} (E : PencilRadicalFrame S A b)
    (x : Vec k n) (hx : x∈S) : x-E.J *ᵥ (E.B *ᵥ x)∈A := by
  apply E.radical.le
  change (fromRows E.W E.B) *ᵥ _=0
  have zero : E.W *ᵥ x=0 := (show x∈E.W.mulVecLin.ker from E.tangent.symm ▸ hx)
  rw [fromRows_mulVec,mulVec_sub,mulVec_mulVec,E.tangentLifts,zero_mulVec,zero,sub_zero,mulVec_sub,E.lift_section,sub_self]
  exact funext (fun i ↦ by cases i <;> rfl)

/-- Restricting the Hessian to the tangent space factors it through
the fixed quotient in both arguments, for every normal parameter. -/
theorem gram_pair [CharZero k] {S A : Submodule k (Vec k n)} (E : PencilRadicalFrame S A b)
    {F : Poly k n} (hom : F.IsHomogeneous 3) (rad : A≤pencilTangentRadical F S)
    (v x y : Vec k n) (hx : x∈S) (hy : y∈S) :
    x ⬝ᵥ hessian F v *ᵥ y=(E.B *ᵥ x) ⬝ᵥ (E.Jᵀ*hessian F v*E.J) *ᵥ (E.B *ᵥ y) := by
  let M := hessian F v
  have kill (u : Vec k n) (hu : u∈A) (w : Vec k n) (hw : w∈S) : w ⬝ᵥ M *ᵥ u=0 := by
    change w ⬝ᵥ hessian F v *ᵥ u=0
    rw [cubicHessian_triple_swap hom,((mem_pencilTangentRadical ..).mp (rad hu)).2 w hw,dotProduct_zero]
  have right := kill _ (E.lift_difference y hy) x hx
  have left := kill _ (E.lift_difference x hx) (E.J *ᵥ (E.B *ᵥ y)) (E.lifted_mem _)
  rw [mulVec_sub,dotProduct_sub,sub_eq_zero] at left right
  change x ⬝ᵥ M *ᵥ y=_
  rw [right,(hessian_isSymm F v).dotProduct_mulVec_comm (x:=x),left,
    (hessian_isSymm F v).dotProduct_mulVec_comm (x:=E.J *ᵥ (E.B *ᵥ y))]
  rw [←mulVec_mulVec,←mulVec_mulVec,Matrix.dotProduct_mulVec (E.B *ᵥ x) E.Jᵀ,vecMul_transpose]

end PencilRadicalFrame
end DimensionGrowth
