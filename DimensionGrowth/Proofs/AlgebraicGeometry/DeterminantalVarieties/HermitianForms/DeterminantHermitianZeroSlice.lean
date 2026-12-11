/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianNonzeroSpectrum

/-! Centering on the slice where the first diagonal entry is zero.
If the off-diagonal column is nonzero, one of the two remaining
diagonal coordinates occurs linearly with nonzero norm coefficient. -/

@[expose] public noncomputable section
open Matrix Module
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

private theorem cons_two {T : Type*} (a : T) (x : Fin 2 → T) :
    Fin.cons (α:=fun _ : Fin 3 ↦ T) a x (2:Fin 3)=x 1 := rfl

theorem hermitianCentered_affineScalar (v w : k) (vnz : v≠0) :
    (∑ t : k,((if w-v*t=0 then (1:ℂ) else 0)-(Fintype.card k:ℂ)⁻¹))=0 := by
  have test (t : k) : w-v*t=0 ↔ t=w/v := by
    rw [sub_eq_zero,eq_div_iff vnz,mul_comm v,eq_comm]
  simp_rw [test,Finset.sum_sub_distrib]
  simp [Fintype.card_ne_zero]

theorem hermitianBorder_zeroDiagonalTerms (deg : finrank k E=2) (u : Vec E 2) (a b : k) (z : E) :
    (hermitianBorder (0:k) u (hermitianBinary a b z)).det=
      (hermitianBorder (0:k) u (hermitianBinary (0:k) 0 z)).det-
        algebraMap k E (a*Algebra.norm k (u 1)+b*Algebra.norm k (u 0)) := by
  simp [Matrix.det_fin_three,hermitianBorder,hermitianBinary,hermitianConj_norm deg,cons_two]
  ring

theorem hermitianBorder_zeroSlice (deg : finrank k E=2) (u : Vec E 2) :
    let q : ℂ := Fintype.card k
    (∑ X : HermitianResidue k E 2,((if (hermitianBorder (0:k) u X.val).det=0 then (1:ℂ) else 0)-q⁻¹))=
      if u=0 then q^4*(1-q⁻¹) else 0 := by
  intro q
  by_cases zu : u=0
  · subst u
    have vanish (X : HermitianResidue k E 2) :
        (hermitianBorder (0:k) (0:Vec E 2) X.val).det=0 := by simp [Matrix.det_fin_three,hermitianBorder,cons_two]
    simp only [vanish,ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hermitianResidue_card deg,Nat.cast_pow]
    rfl
  rw [ite_eq_right zu,←Equiv.sum_comp (hermitianBinaryEquiv deg),Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  let w (z : E) := hermitianBaseProjection k E (hermitianBorder (0:k) u (hermitianBinary (0:k) 0 z)).det
  have constant (z : E) : algebraMap k E (w z)=(hermitianBorder (0:k) u (hermitianBinary (0:k) 0 z)).det := by
    apply hermitianBaseProjection_fixed
    rw [←hermitianAdjoint_det,hermitianBorder_fixed deg 0 u (⟨_,hermitianBinary_fixed deg 0 0 z⟩:HermitianResidue k E 2)]
  have test (a b : k) (z : E) : (hermitianBorder (0:k) u (hermitianBinary a b z)).det=0 ↔
      w z-(a*Algebra.norm k (u 1)+b*Algebra.norm k (u 0))=0 := by
    rw [hermitianBorder_zeroDiagonalTerms deg,←constant,←map_sub,map_eq_zero]
  let term (a b : k) (z : E) : ℂ := (if w z-(a*Algebra.norm k (u 1)+b*Algebra.norm k (u 0))=0 then 1 else 0)-q⁻¹
  change (∑ a : k,∑ z : E,∑ b : k,((if (hermitianBorder (0:k) u (hermitianBinary a b z)).det=0 then (1:ℂ) else 0)-q⁻¹))=0
  simp_rw [test]
  change (∑ a : k,∑ z : E,∑ b : k,term a b z)=0
  by_cases first : u 0≠0
  · have inner (a : k) (z : E) : (∑ b : k,term a b z)=0 := by
      dsimp only [term]
      simp_rw [show ∀ b : k,w z-(a*Algebra.norm k (u 1)+b*Algebra.norm k (u 0))=
        (w z-a*Algebra.norm k (u 1))-Algebra.norm k (u 0)*b by intro b; ring]
      exact hermitianCentered_affineScalar _ _ (Algebra.norm_ne_zero_iff.mpr first)
    simp only [inner,Finset.sum_const_zero]
  have second : u 1≠0 := by
    intro z; apply zu; funext i; fin_cases i <;> simp_all
  have inner (b : k) (z : E) : (∑ a : k,term a b z)=0 := by
    dsimp only [term]
    simp_rw [show ∀ a : k,w z-(a*Algebra.norm k (u 1)+b*Algebra.norm k (u 0))=
      (w z-b*Algebra.norm k (u 0))-Algebra.norm k (u 1)*a by intro a; ring]
    exact hermitianCentered_affineScalar _ _ (Algebra.norm_ne_zero_iff.mpr second)
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [inner,Finset.sum_const_zero]

end DimensionGrowth
