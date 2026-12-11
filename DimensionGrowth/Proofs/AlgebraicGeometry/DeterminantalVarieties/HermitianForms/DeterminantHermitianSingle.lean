/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianRecursion
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence
import Mathlib.Logic.Equiv.Fintype

/-! Rank bounds in the original Hermitian coordinates. Reordering the
diagonal frequencies places all nonzero entries first. Successive
scalar orthogonality then stops at an untwisted smaller matrix space. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

theorem hermitianDetFourier_empty (ψ : AddChar k ℂ) (A : Mat E 0) (s t : ℂ) :
    hermitianDetFourier ψ A s t=t := by
  let O : HermitianResidue k E 0 := ⟨0,Subsingleton.elim ..⟩
  unfold hermitianDetFourier
  rw [Finset.sum_eq_single O]
  · simp [Matrix.det_isEmpty,Matrix.trace]
  · intro X _ off; exact (off (Subsingleton.elim ..)).elim
  · simp

theorem hermitianDetFourier_head {n : ℕ} (deg : finrank k E=2) (ψ : AddChar k ℂ)
    (nt : ψ≠1) (a : Vec k (n+1)) (nz : a 0≠0) (s t : ℂ) :
    hermitianDetFourier ψ (hermitianDiagonalMatrix E a) s t=
      (s-t)*(-(Fintype.card k:ℂ))^n*hermitianDetFourier ψ (hermitianDiagonalMatrix E (Fin.tail a)) 0 1 := by
  simpa only [Fin.cons_self_tail] using determinantHermitian_fourierRecursion deg ψ nt (a 0) nz (Fin.tail a) s t

theorem hermitianDetFourier_permute {n : ℕ} (ψ : AddChar k ℂ) (a : Vec k n) (e : Equiv.Perm (Fin n))
    (s t : ℂ) : hermitianDetFourier ψ (hermitianDiagonalMatrix E a) s t=
      hermitianDetFourier ψ (hermitianDiagonalMatrix E (a ∘ e)) s t := by
  let relabel (p : Equiv.Perm (Fin n)) (M : HermitianResidue k E n) : HermitianResidue k E n :=
    ⟨M.val.submatrix p p,by ext i j; exact congrFun (congrFun M.2 (p i)) (p j)⟩
  let f : HermitianResidue k E n ≃ HermitianResidue k E n := {
    toFun := relabel e.symm
    invFun := relabel e
    left_inv := fun M ↦ Subtype.ext (Matrix.ext fun i j ↦ by simp [relabel])
    right_inv := fun M ↦ Subtype.ext (Matrix.ext fun i j ↦ by simp [relabel]) }
  unfold hermitianDetFourier
  rw [←Equiv.sum_comp f]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  change (if (M.val.submatrix e.symm e.symm).det=0 then s else t)*_ = _
  rw [Matrix.det_submatrix_equiv_self]
  congr 3
  change (hermitianDiagonalMatrix E a*M.val.submatrix e.symm e.symm).trace=
    (hermitianDiagonalMatrix E (a ∘ e)*M.val).trace
  simp only [hermitianDiagonalMatrix,Matrix.trace,Matrix.diag,Matrix.diagonal_mul,Function.comp_apply,submatrix_apply]
  rw [←Equiv.sum_comp e]
  simp

omit [Fintype k] in
theorem hermitianSupport_order {n : ℕ} (a : Vec k n) (r : ℕ)
    (size : (Finset.univ.filter (fun i ↦ a i≠0)).card=r) :
    ∃ e : Equiv.Perm (Fin n),∀ i,a (e i)≠0 ↔ i.val<r := by
  have le : r≤n := by simpa only [←size,Fintype.card_fin,Finset.card_univ] using
    (Finset.card_filter_le (s:=Finset.univ) (p:=fun i ↦ a i≠0))
  let source : {i : Fin n // i.val<r} ≃ Fin r := {
    toFun := fun i ↦ ⟨i.val.val,i.2⟩
    invFun := fun j ↦ ⟨j.castLE le,j.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  let target := Fintype.equivFinOfCardEq (α:={i : Fin n // a i≠0}) (by simpa only [Fintype.card_subtype] using size)
  let f := source.trans target.symm
  refine ⟨f.extendSubtype,fun i ↦ ⟨fun h ↦ by
    by_contra off; exact (f.extendSubtype_not_mem i off) h,f.extendSubtype_mem i⟩⟩

theorem hermitianResidue_card {n : ℕ} (deg : finrank k E=2) :
    Fintype.card (HermitianResidue k E n)=Fintype.card k^(n*n) := by
  induction n with
  | zero =>
    let O : HermitianResidue k E 0 := ⟨0,Subsingleton.elim ..⟩
    exact (Fintype.card_eq_one_iff.mpr ⟨O,fun _ ↦ Subsingleton.elim ..⟩).trans (by simp)
  | succ n ih =>
    rw [←Fintype.card_congr (hermitianBorderEquiv (n:=n) deg),Fintype.card_prod,Fintype.card_prod,
      Fintype.card_fun,Fintype.card_fin,ih,Module.card_eq_pow_finrank (K:=k) (V:=E),deg]
    rw [show (n+1)*(n+1)=1+2*n+n*n by ring,pow_add,pow_add,pow_one,pow_mul]
    ring

theorem hermitianDetFourier_trivial {n : ℕ} (deg : finrank k E=2) (ψ : AddChar k ℂ)
    (A : Mat E n) : ‖hermitianDetFourier ψ A 0 1‖≤(Fintype.card k:ℝ)^(n*n) := by
  unfold hermitianDetFourier
  calc
    _ ≤ ∑ M : HermitianResidue k E n,‖(if M.val.det=0 then (0:ℂ) else 1)*ψ (hermitianBaseProjection k E (A*M.val).trace)‖ :=
      norm_sum_le .. 
    _ ≤ ∑ _ : HermitianResidue k E n,(1:ℝ) := Finset.sum_le_sum fun i _ ↦ by
      split_ifs <;> simp [AddChar.norm_apply]
    _ = _ := by simp [hermitianResidue_card deg]

theorem determinantHermitian_fullRankSingle (deg : finrank k E=2) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (A : Mat E 3) (fixed : frobeniusAdj (k:=k) A=A) (nz : A.det≠0) (s t : ℂ) :
    hermitianDetFourier ψ A s t= -(s-t)*(Fintype.card k:ℂ)^3 := by
  obtain ⟨P,a,pnz,eq,hsize⟩ := determinantHermitian_diagonalization deg A fixed
  have full : A.rank=3 := (Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nz))).trans (Fintype.card_fin 3)
  have nonzero : ∀ i,a i≠0 := fun i ↦ Finset.filter_card_eq (hsize.trans full) i (Finset.mem_univ i)
  rw [hermitianDetFourier_congruence deg ψ A P pnz,eq]
  change hermitianDetFourier ψ (hermitianDiagonalMatrix E a) s t=_
  rw [hermitianDetFourier_head deg ψ nt a (nonzero _) s t,
    hermitianDetFourier_head deg ψ nt (Fin.tail a) (nonzero _) 0 1,
    hermitianDetFourier_head deg ψ nt (Fin.tail (Fin.tail a)) (nonzero _) 0 1,
    hermitianDetFourier_empty]
  ring

theorem matrixPresentation_hermitianFullRankSingle (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ)
    (l : Vec k 9) (A : Mat E 3) (nt : ψ≠1) (fixed : frobeniusAdj (k:=k) A=A) (nz : A.det≠0)
    (trace : ∀ x,algebraMap k E (dot l x)=(A*U x).trace) :
    singleFT ψ (centered F Set.univ) l= -(Fintype.card k:ℂ)^3 := by
  rw [matrixPresentation_hermitianSingle deg F U pres ψ l A trace,determinantHermitian_fullRankSingle deg ψ nt A fixed nz]
  ring

/-- The three nonzero frequencies satisfy the full single-factor table
in the original rational coordinates, with constant one. -/
theorem matrixPresentation_hermitianNonzeroSingle (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ)
    (l : Vec k 9) (A : Mat E 3) (nt : ψ≠1) (fixed : frobeniusAdj (k:=k) A=A) (nonzero : A≠0)
    (trace : ∀ x,algebraMap k E (dot l x)=(A*U x).trace) :
    ‖singleFT ψ (centered F Set.univ) l‖≤(Fintype.card k:ℝ)^(if A.rank=1 then 6 else if A.rank=2 then 4 else 3 : ℕ) := by
  let q : ℂ := Fintype.card k
  obtain ⟨P,a,pnz,eq,size⟩ := determinantHermitian_diagonalization deg A fixed
  obtain ⟨e,order⟩ := hermitianSupport_order a A.rank size
  let b := a ∘ e
  have pos : 0<A.rank := by
    by_contra! zero
    exact nonzero ((determinantFrame_rankLtOne A).mp (by omega))
  have cap : A.rank≤3 := A.rank_le_width
  have first : b 0≠0 := (order 0).mpr pos
  rw [matrixPresentation_hermitianSingle deg F U pres ψ l A trace,hermitianDetFourier_congruence deg ψ A P pnz,eq]
  change ‖hermitianDetFourier ψ (hermitianDiagonalMatrix E a) (1-q⁻¹) (-q⁻¹)‖≤_
  rw [hermitianDetFourier_permute ψ a e]
  change ‖hermitianDetFourier ψ (hermitianDiagonalMatrix E b) (1-q⁻¹) (-q⁻¹)‖≤_
  rw [hermitianDetFourier_head deg ψ nt b first,show (1-q⁻¹)-(-q⁻¹)=1 by ring,one_mul]
  by_cases r₁ : A.rank=1
  · rw [ite_eq_left r₁,norm_mul,norm_pow,norm_neg,Complex.norm_natCast]
    have small := hermitianDetFourier_trivial deg ψ (hermitianDiagonalMatrix E (Fin.tail b))
    calc
      _ ≤ (Fintype.card k:ℝ)^2*(Fintype.card k:ℝ)^(2*2) := mul_le_mul_of_nonneg_left small (by positivity)
      _ = _ := by ring
  have second : Fin.tail b 0≠0 := (order (1:Fin 3)).mpr (by change 1<A.rank; omega)
  rw [hermitianDetFourier_head deg ψ nt (Fin.tail b) second 0 1]
  by_cases r₂ : A.rank=2
  · simp only [r₂,show (2:ℕ)≠1 by decide,ite_false,ite_true,norm_mul,norm_pow,norm_neg,zero_sub,norm_one,one_mul,Complex.norm_natCast,pow_one]
    have small := hermitianDetFourier_trivial deg ψ (hermitianDiagonalMatrix E (Fin.tail (Fin.tail b)))
    calc
      _ ≤ (Fintype.card k:ℝ)^2*((Fintype.card k:ℝ)*(Fintype.card k:ℝ)^(1*1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small (by positivity)) (by positivity)
      _ = _ := by ring
  have third : Fin.tail (Fin.tail b) 0≠0 := (order (2:Fin 3)).mpr (by change 2<A.rank; omega)
  rw [hermitianDetFourier_head deg ψ nt _ third,hermitianDetFourier_empty]
  simp only [r₁,r₂,ite_false,norm_mul,norm_pow,norm_neg,zero_sub,norm_one,one_mul,Complex.norm_natCast,pow_one,pow_zero,mul_one]
  exact le_of_eq (by ring)

end DimensionGrowth
