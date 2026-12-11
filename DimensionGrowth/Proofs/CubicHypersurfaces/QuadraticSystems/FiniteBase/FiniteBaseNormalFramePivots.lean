/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseResidueFrame
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Rectangular adapted frames on fixed coordinate charts. Four columns
pin the normal coordinates and fix the shear. Six further columns pin
the tangent rows without imposing any condition on their normal entries. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {f t n : ℕ}

def normalFramePivot (A : Matrix (Fin (f+t)) (Fin n) k) (u : Fin t → Fin n) (v : Fin f → Fin n) : Prop :=
  (∀ i j,A (Fin.natAdd f i) (u j)=(1:Mat k t) i j) ∧
  (∀ i j,A (Fin.castAdd t i) (u j)=0) ∧ ∀ i j,A (Fin.castAdd t i) (v j)=(1:Mat k f) i j

private theorem surjective_pivot {r : ℕ} (W : Matrix (Fin r) (Fin n) k) (sur : Function.Surjective W.mulVec) :
    ∃ u : Fin r → Fin n, IsUnit (W.submatrix id u).det := by
  have ind : LinearIndependent k W.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,W.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp sur])
  obtain ⟨u,d⟩ := some_minor_ne_zero W ind
  exact ⟨u,isUnit_iff_ne_zero.mpr d⟩

/-- The old tangent/normal coordinates are (S a + B x, T x) in the
normalized frame. All three blocks and all column lists are rational. -/
theorem normalFramePivots_exist (A : Matrix (Fin (f+t)) (Fin n) k) (onto : Function.Surjective A.mulVecLin) :
    ∃ (u : Fin t → Fin n) (v : Fin f → Fin n) (N : Matrix (Fin (f+t)) (Fin n) k)
      (S : Mat k f) (B : Matrix (Fin f) (Fin t) k) (T : Mat k t),
      IsUnit S.det ∧ IsUnit T.det ∧ Function.Surjective N.mulVecLin ∧ normalFramePivot N u v ∧
      ∀ z : Vec k n, front (n:=t) (A *ᵥ z)=S *ᵥ front (n:=t) (N *ᵥ z)+B *ᵥ back (m:=f) (N *ᵥ z) ∧
        back (m:=f) (A *ᵥ z)=T *ᵥ back (m:=f) (N *ᵥ z) := by
  let W := A.submatrix (Fin.natAdd f) id
  let R := A.submatrix (Fin.castAdd t) id
  have joint (a : Vec k f) (x : Vec k t) : ∃ z : Vec k n, R *ᵥ z=a ∧ W *ᵥ z=x := by
    obtain ⟨z,hz⟩ := onto (Fin.append a x)
    exact ⟨z,funext fun i ↦ (congrFun hz (Fin.castAdd t i)).trans (Fin.append_left a x i),
      funext fun i ↦ (congrFun hz (Fin.natAdd f i)).trans (Fin.append_right a x i)⟩
  obtain ⟨u,tu⟩ := surjective_pivot W (fun x ↦ (joint 0 x).imp (fun _ h ↦ h.2))
  let T := W.submatrix id u
  let X := T⁻¹ * W
  let B := R.submatrix id u
  let D := R-B*X
  have pullX (z : Vec k n) : T *ᵥ (X *ᵥ z)=W *ᵥ z := by
    rw [mulVec_mulVec,show T*X=W by rw [show X=_ from rfl,←Matrix.mul_assoc,T.mul_nonsing_inv tu,Matrix.one_mul]]
  have getX (z : Vec k n) (x : Vec k t) (h : W*ᵥz=T*ᵥx) : X*ᵥz=x :=
    (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det T).mpr tu)) ((pullX z).trans h)
  have outD (z : Vec k n) : D*ᵥz=R*ᵥz-B*ᵥ(X*ᵥz) := by rw [show D=_ from rfl,sub_mulVec,mulVec_mulVec]
  have ontoD : Function.Surjective D.mulVec := by
    intro a
    obtain ⟨z,hR,hW⟩ := joint a 0
    refine ⟨z,?_⟩
    rwa [outD,getX z 0 (hW.trans (mulVec_zero _).symm),mulVec_zero,sub_zero]
  obtain ⟨v,su⟩ := surjective_pivot D ontoD
  let S := D.submatrix id v
  let C := S⁻¹*D
  let N : Matrix (Fin (f+t)) (Fin n) k := Fin.append C X
  have getS (z : Vec k n) : S*ᵥ(C*ᵥz)=D*ᵥz := by
    rw [mulVec_mulVec,show S*C=D by rw [show C=_ from rfl,←Matrix.mul_assoc,S.mul_nonsing_inv su,Matrix.one_mul]]
  have first (z : Vec k n) : front (n:=t) (N*ᵥz)=C*ᵥz :=
    funext fun i ↦ congrArg (· ⬝ᵥ z) (Fin.append_left C X i)
  have last (z : Vec k n) : back (m:=f) (N*ᵥz)=X*ᵥz :=
    funext fun i ↦ congrArg (· ⬝ᵥ z) (Fin.append_right C X i)
  have column {a b c : ℕ} (P : Matrix (Fin a) (Fin b) k) (Q : Matrix (Fin b) (Fin n) k) (w : Fin c → Fin n) :
      (P*Q).submatrix id w=P*(Q.submatrix id w) := by ext; rfl
  have Xu : X.submatrix id u=1 := (column _ _ _).trans (T.nonsing_inv_mul tu)
  have Du : D.submatrix id u=0 := by
    change R.submatrix id u-(B*X).submatrix id u=0
    rw [column,Xu,Matrix.mul_one,show R.submatrix id u=B from rfl,sub_self]
  have Cu : C.submatrix id u=0 := by rw [show C=_ from rfl,column,Du,Matrix.mul_zero]
  have Cv : C.submatrix id v=1 := (column _ _ _).trans (S.nonsing_inv_mul su)
  refine ⟨u,v,N,S,B,T,su,tu,?_,?_,?_⟩
  · intro y
    let a : Vec k f := front y
    let x : Vec k t := back y
    obtain ⟨z,hR,hW⟩ := joint (S*ᵥa+B*ᵥx) (T*ᵥx)
    have hx := getX z x hW
    have ha : C*ᵥz=a := (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det S).mpr su)) (by
      rw [getS,outD,hR,hx,add_sub_cancel_right])
    refine ⟨z,?_⟩
    exact (Fin.append_castAdd_natAdd (f:=N*ᵥz)).symm.trans ((congrArg₂ Fin.append ((first z).trans ha)
      ((last z).trans hx)).trans Fin.append_castAdd_natAdd)
  · refine ⟨fun i j ↦ (congrFun (Fin.append_right C X i) _).trans (congrFun (congrFun Xu i) j),
      fun i j ↦ (congrFun (Fin.append_left C X i) _).trans (congrFun (congrFun Cu i) j),
      fun i j ↦ (congrFun (Fin.append_left C X i) _).trans (congrFun (congrFun Cv i) j)⟩
  · intro z
    rw [first,last,getS,pullX,outD]
    exact ⟨(sub_add_cancel _ _).symm,rfl⟩

end DimensionGrowth
