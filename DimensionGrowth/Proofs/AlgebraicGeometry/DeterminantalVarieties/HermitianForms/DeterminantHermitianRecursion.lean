/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianTransform

/-! At a nonzero diagonal frequency the outer scalar sum kills every
singular principal block. For an invertible principal block the
one singular scalar is the Schur complement. The column sum is then
the nondegenerate Hermitian Gauss sum. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

def hermitianDiagonalMatrix (E : Type) [Field E] [Algebra k E] {n : ℕ} (a : Vec k n) : Mat E n :=
  diagonal (algebraMap k E ∘ a)

omit [Fintype E] in
theorem hermitianBorder_trace {n : ℕ} (b : k) (a : Vec k n) (c : k) (u : Vec E n) (X : Mat E n) :
    hermitianBaseProjection k E (hermitianDiagonalMatrix E (Fin.cons b a)*hermitianBorder c u X).trace=
      b*c+hermitianBaseProjection k E (hermitianDiagonalMatrix E a*X).trace := by
  have scalar : (hermitianDiagonalMatrix E (Fin.cons b a)*hermitianBorder c u X).trace=
      algebraMap k E (b*c)+(hermitianDiagonalMatrix E a*X).trace := by
    simp only [hermitianDiagonalMatrix,Matrix.trace,Matrix.diag,Matrix.diagonal_mul,Function.comp_apply,
      map_mul,Fin.sum_univ_succ,hermitianBorder,of_apply,Fin.cons_zero,Fin.cons_succ]
  rw [scalar,map_add,hermitianBaseProjection_algebraMap]

private theorem hermitianScalar_orth (ψ : AddChar k ℂ) (nt : ψ≠1) (b w : k) (bnz : b≠0) :
    (∑ c : k,ψ (b*c+w))=0 := by
  simp_rw [AddChar.map_add_eq_mul,←Finset.sum_mul,mul_comm b,AddChar.sum_mulShift b (AddChar.IsPrimitive.of_ne_one nt)]
  simp [bnz]

theorem hermitianBorder_scalarSum {n : ℕ} (deg : finrank k E=2) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (b w : k) (bnz : b≠0) (u : Vec E n) (X : HermitianResidue k E n) (s t : ℂ) :
    (∑ c : k,(if (hermitianBorder c u X.val).det=0 then s else t)*ψ (b*c+w))=
      if X.val.det=0 then 0 else (s-t)*ψ (b*hermitianMatrixValue (k:=k) X.val⁻¹ u+w) := by
  by_cases z : X.val.det=0
  · rw [ite_eq_left z]
    have same (c : k) : (hermitianBorder c u X.val).det=(hermitianBorder (0:k) u X.val).det := by
      rw [hermitianBorder_det c,z,mul_zero,zero_add]
    simp_rw [same,←Finset.mul_sum,hermitianScalar_orth ψ nt b w bnz,mul_zero]
  rw [ite_eq_right z]
  let w₀ := hermitianMatrixValue (k:=k) X.val⁻¹ u
  have val : algebraMap k E w₀=(hermitianConj k E ∘ u) ⬝ᵥ (X.val⁻¹ *ᵥ u) :=
    hermitianMatrixValue_lift deg _ (hermitianAdjoint_invOfFixed X z) u
  have sol : X.val *ᵥ (X.val⁻¹ *ᵥ u)=u := by rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr z),one_mulVec]
  have root := hermitianBorder_root X z u _ sol w₀ val
  have weight (c : k) : (if (hermitianBorder c u X.val).det=0 then s else t)*ψ (b*c+w)=
      (if c=w₀ then (s-t)*ψ (b*w₀+w) else 0)+t*ψ (b*c+w) := by
    rw [if_congr (root c) rfl rfl]
    by_cases hit : c=w₀ <;> simp [hit]
    ring
  simp_rw [weight,Finset.sum_add_distrib,←Finset.mul_sum,hermitianScalar_orth ψ nt b w bnz,mul_zero,add_zero]
  simp [w₀]

theorem determinantHermitian_fourierRecursion {n : ℕ} (deg : finrank k E=2) (ψ : AddChar k ℂ)
    (nt : ψ≠1) (b : k) (bnz : b≠0) (a : Vec k n) (s t : ℂ) :
    hermitianDetFourier ψ (hermitianDiagonalMatrix E (Fin.cons b a)) s t=
      (s-t)*(-(Fintype.card k:ℂ))^n*hermitianDetFourier ψ (hermitianDiagonalMatrix E a) 0 1 := by
  let order : (HermitianResidue k E n × (Vec E n × k)) ≃ (k × (Vec E n × HermitianResidue k E n)) := {
    toFun := fun z ↦ (z.2.2,z.2.1,z.1)
    invFun := fun z ↦ (z.2.2,z.2.1,z.1)
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  let e := order.trans (hermitianBorderEquiv deg)
  unfold hermitianDetFourier
  rw [←Equiv.sum_comp e,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  let w := hermitianBaseProjection k E (hermitianDiagonalMatrix E a*X.val).trace
  change (∑ u : Vec E n,∑ c : k,(if (hermitianBorder c u X.val).det=0 then s else t)*
    ψ (hermitianBaseProjection k E (hermitianDiagonalMatrix E (Fin.cons b a)*hermitianBorder c u X.val).trace))=_
  simp_rw [hermitianBorder_trace]
  change (∑ u : Vec E n,∑ c : k,(if (hermitianBorder c u X.val).det=0 then s else t)*ψ (b*c+w))=_
  simp_rw [hermitianBorder_scalarSum deg ψ nt b w bnz]
  by_cases z : X.val.det=0
  · simp [z]
  have inv : IsUnit X.val⁻¹ := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (X.val.det_nonsing_inv_mul_det (isUnit_iff_ne_zero.mpr z)))
  have rank : X.val⁻¹.rank=n := (Matrix.rank_of_isUnit _ inv).trans (Fintype.card_fin n)
  have gauss := determinantHermitian_matrixGauss deg ψ nt b bnz X.val⁻¹ (hermitianAdjoint_invOfFixed X z)
  simp only [rank,Nat.sub_self,pow_zero,one_mul] at gauss
  simp only [z,ite_false,one_mul,AddChar.map_add_eq_mul,←Finset.mul_sum,←Finset.sum_mul,gauss]
  ring

end DimensionGrowth
