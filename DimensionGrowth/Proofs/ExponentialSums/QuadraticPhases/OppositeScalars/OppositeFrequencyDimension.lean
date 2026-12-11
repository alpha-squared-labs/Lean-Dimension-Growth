/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftCriticalFibre
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! The exceptional full scalar sum imposes a further genuine quadric
on the compatible frequencies at every nonzero Hessian rank. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

@[expose] def oppositeDualZero (A : Mat k n) : Set (Vec k n) := {v | ∃ u, A *ᵥ u=v ∧ quad A u=0}

/-- On the actual row space, a linear section defines the dual quadratic
level by a homogeneous polynomial. The zero level is independent of the
section, and the polynomial is nonzero on this space at positive rank. -/
theorem oppositeDualZero_polynomial [NeZero (2:k)] (A : Mat k n) (sym : A.IsSymm) (positive : 0 < A.rank) :
    ∃ P : Poly k n, P.IsHomogeneous 2 ∧ (∀ u, eval (A *ᵥ u) P=quad A u) ∧
      ∃ v ∈ A.mulVecLin.range, eval v P≠0 := by
  let W := A.mulVecLin.range
  obtain ⟨J,left⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  obtain ⟨R,right⟩ := A.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr A.mulVecLin.surjective_rangeRestrict)
  let M := R.comp J
  have recover (u : Vec k n) : A *ᵥ M (A *ᵥ u) = A *ᵥ u := by
    let v := A.mulVecLin.rangeRestrict u
    have lv : J v.val=v := DFunLike.congr_fun left v
    have rv : A.mulVecLin.rangeRestrict (R v)=v := DFunLike.congr_fun right v
    change A *ᵥ R (J v.val)=v.val
    rw [lv]; exact congrArg Subtype.val rv
  let Q := ∑ i:Fin n, X i*linForm (A i)
  have quadHom : Q.IsHomogeneous 2 := by
    apply IsHomogeneous.sum
    intro i _
    apply (isHomogeneous_X k i).mul (show (linForm (A i)).IsHomogeneous 1 from
      IsHomogeneous.sum _ _ _ fun j _ ↦ (isHomogeneous_X k j).C_mul _)
  have val (u : Vec k n) : eval u Q=quad A u := by simp [Q,quad,linForm,dot,Matrix.mulVec,dotProduct]
  let P := linearPullback M Q
  have p (u) : eval (A *ᵥ u) P=quad A u := by
    rw [show P=_ from rfl,eval_linearPullback,val]
    change M (A *ᵥ u) ⬝ᵥ A *ᵥ M (A *ᵥ u) = u ⬝ᵥ A *ᵥ u
    rw [recover,sym.dotProduct_mulVec_comm,recover]
  refine ⟨P,homogeneous_linearPullback M quadHom,p,?_⟩
  let := invertibleOfNonzero (NeZero.ne (2:k))
  have nonzero : A.toBilin'≠0 := by
    intro z
    have zero : A=0 := Matrix.toBilin'.map_eq_zero_iff.mp z
    simp [zero] at positive
  have symB : LinearMap.IsSymm A.toBilin' := ⟨fun x y ↦ by
    simp only [Matrix.toBilin'_apply',RingHom.id_apply]; exact sym.dotProduct_mulVec_comm⟩
  obtain ⟨x,qx⟩ := LinearMap.BilinForm.exists_bilinForm_self_ne_zero nonzero symB
  rw [Matrix.toBilin'_apply'] at qx
  exact ⟨A *ᵥ x,⟨x,rfl⟩,p x ▸ (show quad A x≠0 from qx)⟩

theorem oppositeDualZero_dimension [Infinite k] [NeZero (2:k)] (A : Mat k n) (sym : A.IsSymm) (positive : 0<A.rank) :
    dimAtMost (oppositeDualZero A) (A.rank-1:ℕ) := by
  obtain ⟨P,_,value,proper⟩ := oppositeDualZero_polynomial A sym positive
  refine affineFibre_properPolynomial (oppositeDualZero A) 0 A.mulVecLin.range ?_ ?_ P ?_ ?_
  · rw [finrank_range_mulVecLin]; omega
  · rintro v ⟨u,rfl,_⟩; rw [sub_zero]; exact ⟨u,rfl⟩
  · rintro v ⟨u,rfl,zero⟩; exact (value u).trans zero
  · simpa only [zero_add] using proper

end DimensionGrowth
