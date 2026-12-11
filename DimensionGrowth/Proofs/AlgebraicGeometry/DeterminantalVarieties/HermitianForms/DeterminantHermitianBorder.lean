/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianGauss
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-! A Hermitian matrix splits into a residue-field diagonal entry,
an extension-field column and a smaller Hermitian matrix. Both
directions use the actual Frobenius-fixed matrix space. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

abbrev HermitianResidue (k E : Type) [Field k] [Fintype k] [Field E] [Algebra k E] (n : ℕ) :=
  {M : Mat E n // hermitianAdjoint k M=M}

omit [Fintype E] in
theorem hermitianBaseProjection_fixed (c : E) (fixed : hermitianConj k E c=c) :
    algebraMap k E (hermitianBaseProjection k E c)=c := by
  obtain ⟨t,rfl⟩ := (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap c).mp fixed
  rw [hermitianBaseProjection_algebraMap]

def hermitianBorder {n : ℕ} (t : k) (u : Vec E n) (X : Mat E n) : Mat E (n+1) :=
  of <| Fin.cons (Fin.cons (algebraMap k E t) (hermitianConj k E ∘ u))
    (fun i ↦ Fin.cons (u i) (X i))

theorem hermitianBorder_fixed {n : ℕ} (deg : finrank k E=2) (t : k) (u : Vec E n)
    (X : HermitianResidue k E n) :
    hermitianAdjoint k (hermitianBorder t u X.val)=hermitianBorder t u X.val := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases
  · exact (FiniteField.frobeniusAlgHom k E).commutes t
  · rfl
  · exact hermitianConj_involutive deg _
  · exact congrFun (congrFun X.2 _) _

def hermitianBorderEquiv {n : ℕ} (deg : finrank k E=2) :
    (k × (Vec E n × HermitianResidue k E n)) ≃ HermitianResidue k E (n+1) where
  toFun := fun ⟨t,u,X⟩ ↦ ⟨hermitianBorder t u X.val,hermitianBorder_fixed deg t u X⟩
  invFun := fun M ↦ (hermitianBaseProjection k E (M.val 0 0),fun i ↦ M.val i.succ 0,
    ⟨M.val.submatrix Fin.succ Fin.succ,by ext i j; exact congrFun (congrFun M.2 i.succ) j.succ⟩)
  left_inv := by
    rintro ⟨t,u,X⟩
    exact Prod.ext (hermitianBaseProjection_algebraMap t) rfl
  right_inv := by
    intro M
    apply Subtype.ext
    ext i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact hermitianBaseProjection_fixed _ (congrFun (congrFun M.2 0) 0)
    · exact congrFun (congrFun M.2 0) _
    · rfl
    · rfl

omit [Fintype E] in
theorem hermitianBorder_det {n : ℕ} (t : k) (u : Vec E n) (X : Mat E n) :
    (hermitianBorder t u X).det=algebraMap k E t*X.det+(hermitianBorder (0:k) u X).det := by
  rw [det_succ_row_zero,det_succ_row_zero (hermitianBorder (0:k) u X),Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [hermitianBorder,of_apply,Fin.cons_zero,Fin.cons_succ,map_zero,
    Fin.val_zero,pow_zero,one_mul,mul_zero,zero_mul,zero_add]
  rfl

omit [Fintype E] in
theorem hermitianBorder_root {n : ℕ} (X : HermitianResidue k E n)
    (nz : X.val.det≠0) (u : Vec E n) (y : Vec E n) (sol : X.val *ᵥ y=u)
    (s : k) (val : algebraMap k E s=(hermitianConj k E ∘ u) ⬝ᵥ y) :
    ∀ t : k,(hermitianBorder t u X.val).det=0 ↔ t=s := by
  have null : hermitianBorder s u X.val *ᵥ Fin.cons (1:E) (-y)=0 := by
    funext i
    induction i using Fin.cases with
    | zero => change (∑ j : Fin (n+1),_)=0
              rw [Fin.sum_univ_succ]
              simp [hermitianBorder,dotProduct,Finset.sum_neg_distrib] at val ⊢
              rw [val,add_neg_cancel]
    | succ i => change (∑ j : Fin (n+1),_)=0
                rw [Fin.sum_univ_succ]
                have eq := congrFun sol i
                simpa [hermitianBorder,Matrix.mulVec,dotProduct,sub_eq_add_neg] using sub_eq_zero.mpr eq.symm
  have nonzero : (Fin.cons (1:E) (-y):Vec E (n+1))≠0 := by
    intro eq
    have val := congrFun eq (0:Fin (n+1))
    change (1:E)=0 at val
    exact one_ne_zero val
  have zero : (hermitianBorder s u X.val).det=0 := by
    by_contra inv
    exact nonzero ((Matrix.mulVec_injective_of_det_ne_zero inv) (null.trans (by simp)))
  rw [hermitianBorder_det] at zero
  intro t
  rw [hermitianBorder_det,←sub_eq_zero]
  constructor
  · intro eq
    apply (algebraMap k E).injective
    apply mul_right_cancel₀ nz
    linear_combination eq-zero
  · rintro rfl
    simpa using zero

end DimensionGrowth
