/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputNormAxisFrame
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! An orthogonal basis for the original ground-field binary form keeps
its two nonzero diagonal entries and the open at both endpoints. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k]

namespace SixOutputConjugate

/-- The normalized five-plus-two-plus-three family, with arbitrary
invertible symmetric binary matrix and possibly zero residual cube. -/
def standardModel (A : Mat k 2) (sym : A.IsSymm) (unit : IsUnit A) (c : k) : SixPolarBinaryModel k where
  ternary := { ternarySquareCentreNormalForms k with
    residual := C c*X (2:Fin 3)^3
    cubic := by simpa using (((isHomogeneous_X k (2:Fin 3)).pow 3).C_mul c) }
  factor := LinearMap.proj 0
  matrix := A
  symmetric := sym
  nonsingular := unit
  mixed := 0
  homogeneous := fun _ ↦ isHomogeneous_zero ..

private theorem binaryDiagonal [NeZero (2:k)] (A : Mat k 2) (sym : A.IsSymm) (unit : IsUnit A) :
    ∃ (U : Vec k 2 ≃ₗ[k] Vec k 2) (d : Fin 2 → k), IsUnit (diagonal d) ∧ (∀ i,d i≠0) ∧
      ∀ w,quad A (U w)=quad (diagonal d) w := by
  let := invertibleOfNonzero (NeZero.ne (2:k))
  have sy : LinearMap.IsSymm A.toBilin' := ⟨fun x y ↦ by
    simp only [Matrix.toBilin'_apply',RingHom.id_apply];exact sym.dotProduct_mulVec_comm⟩
  obtain ⟨b,orth⟩ : ∃ b : Basis (Fin 2) k (Vec k 2), A.toBilin'.IsOrthoᵢ b := by
    have h := LinearMap.BilinForm.exists_orthogonal_basis sy
    rwa [show finrank k (Vec k 2)=2 from finrank_fin_fun k] at h
  let P : Mat k 2 := Matrix.of fun i j ↦ b j i
  have uP : IsUnit P := Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr b.linearIndependent)
  let d (i : Fin 2) := A.toBilin' (b i) (b i)
  have diag : Pᵀ*A*P=diagonal d := by
    ext i j
    rw [Matrix.mul_assoc]
    change b i ⬝ᵥ A *ᵥ b j=_
    rw [←Matrix.toBilin'_apply',diagonal_apply]
    split_ifs with eq
    · subst j;rfl
    · exact orth eq
  have uT : IsUnit Pᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [det_transpose];exact (Matrix.isUnit_iff_isUnit_det _).mp uP)
  have ud : IsUnit (diagonal d) := diag ▸ (uT.mul unit).mul uP
  let U := LinearEquiv.ofBijective P.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr uP,Matrix.mulVec_surjective_iff_isUnit.mpr uP⟩
  refine ⟨U,d,ud,fun i ↦ (Pi.isUnit_iff.mp (Matrix.isUnit_diagonal.mp ud) i).ne_zero,fun w ↦ ?_⟩
  change P *ᵥ w ⬝ᵥ A *ᵥ (P *ᵥ w)=w ⬝ᵥ diagonal d *ᵥ w
  rw [←diag]
  symm
  rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

end SixOutputConjugate
open SixOutputConjugate

/-- A single residue-field frame realizes the normalized model in the
original cubic and preserves the original ternary nonvanishing mask. -/
theorem sixOutput_normAxis_model [NeZero (2:k)] [NeZero (3:k)] (F : Poly k 10)
    (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3))) (M : SixPolarBinaryModel k)
    (active : M.factor≠0) (b : Vec k 3) (nb : b≠0) (on : M.ternary.mapValue b=0)
    (factorZero : M.factor b=0) (mixedZero : M.linearTerm b=0)
    (form : ∀ a w x,eval (e.symm (a,Fin.append w x)) F=dot a (M.ternary.mapValue x)+M.tailValue w x) :
    ∃ (E : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3))) (N : SixPolarBinaryModel k) (c : k),
      (∀ x,N.ternary.mapValue x=ternarySquareCentreMap x) ∧ (∀ x,N.factor x=x 0) ∧
      (∀ i,N.mixed i=0) ∧ (∀ x,eval x N.ternary.residual=c*(x 2)^3) ∧
      (∀ i,N.matrix i i≠0) ∧
      (∀ a w x,eval (E.symm (a,Fin.append w x)) F=dot a (N.ternary.mapValue x)+N.tailValue w x) ∧
      ∀ y,N.ternary.mapValue (back (m:=2) (E y).2)=0 ↔ M.ternary.mapValue (back (m:=2) (e y).2)=0 := by
  obtain ⟨e',c,frame,mask⟩ := sixOutput_normAxis_frame F e M active b nb on factorZero mixedZero form
  obtain ⟨U,d,unit,regular,values⟩ := binaryDiagonal M.matrix M.symmetric M.nonsingular
  let N := standardModel (diagonal d) (isSymm_diagonal d) unit c
  let split := splitEndpointCoordinates k 2 3
  let V := (split.trans (U.symm.prodCongr (LinearEquiv.refl k (Vec k 3)))).trans split.symm
  let E := e'.trans ((LinearEquiv.refl k (Vec k 5)).prodCongr V)
  have outputs (x : Vec k 3) : N.ternary.mapValue x=ternarySquareCentreMap x := ternarySquareCentreNormalForms_value x
  have res (x : Vec k 3) : eval x N.ternary.residual=c*(x 2)^3 := by
    change eval x (C c*X (2:Fin 3)^3)=_;simp
  have undo (w : Vec k 2) (x : Vec k 3) : V.symm (Fin.append w x)=Fin.append (U w) x := by
    change Fin.append (U (front (Fin.append w x))) (back (Fin.append w x))=_
    rw [show front (Fin.append w x)=w from funext (Fin.append_left w x),
      show back (Fin.append w x)=x from funext (Fin.append_right w x)]
  refine ⟨E,N,c,outputs,fun _ ↦ rfl,fun _ ↦ rfl,res,fun i ↦ by simpa [N,standardModel] using regular i,?_,?_⟩
  · intro a w x
    change eval (e'.symm (a,V.symm (Fin.append w x))) F=_
    have zero : N.linearTerm x=0 := funext fun i ↦ by simp [N,standardModel,SixPolarBinaryModel.linearTerm]
    rw [undo,frame,values,outputs,SixPolarBinaryModel.tailValue,zero,res]
    change _=dot a (ternarySquareCentreMap x)+(x 0*quad (diagonal d) w+0 ⬝ᵥ w+c*(x 2)^3)
    rw [zero_dotProduct,add_zero,add_assoc]
  · intro y
    have normal (z : Vec k (2+3)) : back (m:=2) (V z)=back z := by
      change back (Fin.append (U.symm (front z)) (back z))=back z
      exact funext (Fin.append_right (U.symm (front z)) (back z))
    change N.ternary.mapValue (back (V (e' y).2))=0 ↔ _
    rw [normal,outputs]
    exact mask y

end DimensionGrowth
