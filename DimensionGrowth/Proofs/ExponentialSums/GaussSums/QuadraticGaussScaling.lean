/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.ScalarSums
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Scaling a quadratic Gauss sum by a nonzero scalar multiplies it
by the corresponding quadratic character to the *actual* rank, over
the residue field itself, including degenerate and nonsplit forms. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] [DecidableEq k] {n : ℕ}

private theorem squareGauss_character (ψ : AddChar k ℂ) (nontriv : ψ≠1) (odd : ringChar k≠2)
    (c : k) (nc : c≠0) : ∑ x : k,ψ (c*x^2)=∑ y : k,(quadraticChar k y:ℂ)*ψ (c*y) := by
  classical
  have fibre (y : k) : ((Finset.univ.filter (fun x : k ↦ x^2=y)).card:ℂ)=(quadraticChar k y:ℂ)+1 := by
    have count : ((Finset.univ.filter (fun x : k ↦ x^2=y)).card:ℤ)=quadraticChar k y+1 := by
      simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts odd y
    exact_mod_cast count
  rw [←Finset.sum_fiberwise' Finset.univ (fun x : k ↦ x^2) (fun y ↦ ψ (c*y))]
  simp only [Finset.sum_const,nsmul_eq_mul,fibre,add_mul,one_mul,Finset.sum_add_distrib]
  have vanish : (∑ y : k,ψ (c*y))=0 := by simpa [mul_comm c,nc] using AddChar.sum_mulShift c (AddChar.IsPrimitive.of_ne_one nontriv)
  rw [vanish,add_zero]

private theorem squareGauss_scaling (ψ : AddChar k ℂ) (nontriv : ψ≠1) (odd : ringChar k≠2)
    (t c : k) (nt : t≠0) (nc : c≠0) : ∑ x : k,ψ ((t*c)*x^2)=(quadraticChar k t:ℂ)*∑ x : k,ψ (c*x^2) := by
  classical
  rw [squareGauss_character ψ nontriv odd _ (mul_ne_zero nt nc),squareGauss_character ψ nontriv odd _ nc,
    ←Equiv.sum_comp (Equiv.mulLeft₀ t nt) (fun y : k ↦ (quadraticChar k y:ℂ)*ψ (c*y)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  change _=(quadraticChar k t:ℂ)*((quadraticChar k (t*y):ℂ)*ψ (c*(t*y)))
  have mult : (quadraticChar k (t*y):ℂ)=(quadraticChar k t:ℂ)*(quadraticChar k y:ℂ) := by simp only [map_mul,Int.cast_mul]
  rw [mult,show c*(t*y)=t*c*y by ring]
  have sq : (quadraticChar k t:ℂ)^2=1 := by exact_mod_cast quadraticChar_sq_one nt
  linear_combination -((quadraticChar k y:ℂ)*ψ (t*c*y))*sq

private theorem quadraticGauss_diagonal (ψ : AddChar k ℂ) (odd : ringChar k≠2) (A : Mat k n) (sym : A.IsSymm) :
    ∃ w : Fin n → k, (Finset.univ.filter (fun i ↦ w i≠0)).card=A.rank ∧
      (∃ u : k,u≠0 ∧ ∏ i,w i=u^2*A.det) ∧
      ∀ s : k,(∑ x : Vec k n,ψ (s*quad A x))=∏ i,∑ z : k,ψ ((s*w i)*z^2) := by
  classical
  let := invertibleOfNonzero (Ring.two_ne_zero odd)
  have symB : LinearMap.IsSymm A.toBilin' := ⟨fun x y ↦ by
    simp only [Matrix.toBilin'_apply',RingHom.id_apply]; exact sym.dotProduct_mulVec_comm⟩
  obtain ⟨b,orth⟩ : ∃ b : Basis (Fin n) k (Vec k n), A.toBilin'.IsOrthoᵢ b := by
    have ex := LinearMap.BilinForm.exists_orthogonal_basis symB
    rw [show finrank k (Fin n → k)=n from finrank_fin_fun k] at ex
    exact ex
  let M : Mat k n := Matrix.of fun i j ↦ b j i
  let w (i : Fin n) := A.toBilin' (b i) (b i)
  have unit : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr b.linearIndependent)
  have diag : Mᵀ*A*M=diagonal w := by
    ext i j
    rw [Matrix.mul_assoc]
    change b i ⬝ᵥ A *ᵥ b j=_
    rw [←Matrix.toBilin'_apply',diagonal_apply]
    split_ifs with ij
    · subst j; rfl
    · exact orth ij
  have rank : (Finset.univ.filter (fun i ↦ w i≠0)).card=A.rank := by
    have det := M.isUnit_iff_isUnit_det.mp unit
    rw [←Fintype.card_subtype,←Matrix.rank_diagonal,←diag,rank_mul_eq_left_of_isUnit_det M _ det,
      rank_mul_eq_right_of_isUnit_det _ A (by rwa [det_transpose])]
  let e := Equiv.ofBijective M.mulVecLin ⟨Matrix.mulVec_injective_iff_isUnit.mpr unit,Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩
  have form (x : Vec k n) : quad A (e x)=∑ i, w i*(x i)^2 := by
    change M *ᵥ x ⬝ᵥ A *ᵥ (M *ᵥ x)=_
    rw [show M *ᵥ x ⬝ᵥ A *ᵥ (M *ᵥ x)=x ⬝ᵥ (Mᵀ*A*M) *ᵥ x by
      symm; rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose],diag]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mulVec_diagonal]
    ring
  refine ⟨w,rank,⟨M.det,isUnit_iff_ne_zero.mp (M.isUnit_iff_isUnit_det.mp unit),?_⟩,?_⟩
  · have determinant := congrArg Matrix.det diag
    rw [det_mul,det_mul,det_transpose,det_diagonal] at determinant
    rw [←determinant]; ring
  · intro s
    rw [←e.sum_comp,Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [form,Finset.mul_sum]
    have convert (D : Finset (Fin n)) : ψ (∑ i∈D,s*(w i*x i^2))=∏ i∈D,ψ ((s*w i)*x i^2) := by
      induction D using Finset.induction_on with
      | empty => simp
      | @insert i D hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,AddChar.map_add_eq_mul,ih,mul_assoc]
    exact convert Finset.univ

theorem quadraticGauss_rankScaling (ψ : AddChar k ℂ) (nontriv : ψ≠1) (odd : ringChar k≠2)
    (A : Mat k n) (sym : A.IsSymm) (t : k) (nt : t≠0) :
    (∑ x : Vec k n,ψ (t*quad A x))=(quadraticChar k t:ℂ)^A.rank * ∑ x : Vec k n,ψ (quad A x) := by
  obtain ⟨w,rank,_,product⟩ := quadraticGauss_diagonal ψ odd A sym
  rw [product,show (∑ x : Vec k n,ψ (quad A x))=∏ i,∑ z : k,ψ (w i*z^2) by simpa using product 1]
  let χ : ℂ := quadraticChar k t
  have scale (i) : (∑ z : k,ψ ((t*w i)*z^2))=(if w i≠0 then χ else 1)*∑ z : k,ψ (w i*z^2) := by
    by_cases nz : w i=0
    · simp [nz]
    · simpa [nz,χ] using squareGauss_scaling ψ nontriv odd t (w i) nt nz
  simp_rw [scale]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [←Finset.prod_filter,Finset.prod_const,rank]

end DimensionGrowth
