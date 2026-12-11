/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianBorder

/-! Finite Fourier transforms of functions taking one value on singular
Hermitian matrices and another on invertible ones. The trace frequency
and additive character are taken in the residue field. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

def hermitianDetFourier {n : ℕ} (ψ : AddChar k ℂ) (A : Mat E n) (singular regular : ℂ) : ℂ :=
  ∑ M : HermitianResidue k E n, (if M.val.det=0 then singular else regular)*
    ψ (hermitianBaseProjection k E (A*M.val).trace)

omit [Fintype E] in
theorem hermitianAdjoint_mul {m n r : ℕ} (A : Matrix (Fin m) (Fin n) E) (B : Matrix (Fin n) (Fin r) E) :
    hermitianAdjoint k (A*B)=hermitianAdjoint k B*hermitianAdjoint k A := by
  have mul : (A*B).map (hermitianConj k E)=A.map (hermitianConj k E)*B.map (hermitianConj k E) :=
    Matrix.ext fun i j ↦ (hermitianConj k E).map_matrix_mul A B i j
  rw [hermitianAdjoint,mul,transpose_mul]
  rfl

theorem hermitianAdjoint_involutive {m n : ℕ} (deg : finrank k E=2) (A : Matrix (Fin m) (Fin n) E) :
    hermitianAdjoint k (hermitianAdjoint k A)=A := by
  ext i j
  exact hermitianConj_involutive deg _

omit [Fintype E] in
theorem hermitianAdjoint_one {n : ℕ} : hermitianAdjoint k (1:Mat E n)=1 := by
  simp [hermitianAdjoint,Matrix.map_one]

omit [Fintype E] in
theorem hermitianAdjoint_det {n : ℕ} (A : Mat E n) :
    (hermitianAdjoint k A).det=hermitianConj k E A.det := by
  rw [hermitianAdjoint,det_transpose]
  exact ((hermitianConj k E).map_det A).symm

omit [Fintype E] in
theorem hermitianAdjoint_invOfFixed {n : ℕ} (X : HermitianResidue k E n) (nz : X.val.det≠0) :
    hermitianAdjoint k X.val⁻¹=X.val⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  have inv := congrArg (hermitianAdjoint k) (Matrix.mul_nonsing_inv X.val (isUnit_iff_ne_zero.mpr nz))
  rwa [hermitianAdjoint_mul,X.2,hermitianAdjoint_one] at inv

theorem hermitianDetFourier_congruence {n : ℕ} (deg : finrank k E=2) (ψ : AddChar k ℂ)
    (A P : Mat E n) (nz : P.det≠0) (s t : ℂ) :
    hermitianDetFourier ψ A s t=hermitianDetFourier ψ (hermitianAdjoint k P*A*P) s t := by
  let f (M : HermitianResidue k E n) : HermitianResidue k E n := ⟨P*M.val*hermitianAdjoint k P,by
    rw [hermitianAdjoint_mul,hermitianAdjoint_mul,hermitianAdjoint_involutive deg,M.2,Matrix.mul_assoc]⟩
  have punit := isUnit_iff_ne_zero.mpr nz
  have undo (M : HermitianResidue k E n) :
      P⁻¹*(f M).val*hermitianAdjoint k P⁻¹=M.val := by
    change P⁻¹*(P*M.val*hermitianAdjoint k P)*hermitianAdjoint k P⁻¹=M.val
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ punit,one_mul,Matrix.mul_assoc,
      ←hermitianAdjoint_mul,Matrix.nonsing_inv_mul _ punit,hermitianAdjoint_one,mul_one]
  have inj : Function.Injective f := fun M N eq ↦ Subtype.ext ((undo M).symm.trans ((congrArg
    (fun Z : HermitianResidue k E n ↦ P⁻¹*Z.val*hermitianAdjoint k P⁻¹) eq).trans (undo N)))
  let e := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  unfold hermitianDetFourier
  rw [←Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro M _
  have nonsing : (hermitianAdjoint k P).det≠0 := by rw [hermitianAdjoint_det]; exact (map_ne_zero _).mpr nz
  have indicator : (f M).val.det=0 ↔ M.val.det=0 := by
    change (P*M.val*hermitianAdjoint k P).det=0 ↔ _
    simp only [det_mul,mul_eq_zero,nz,nonsing,false_or,or_false]
  change (if (f M).val.det=0 then s else t)*_ = _
  simp only [indicator]
  congr 3
  change (A*(P*M.val*hermitianAdjoint k P)).trace=((hermitianAdjoint k P*A*P)*M.val).trace
  rw [←Matrix.mul_assoc,trace_mul_comm,←Matrix.mul_assoc,←Matrix.mul_assoc]

theorem matrixPresentation_hermitianSingle (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ)
    (l : Vec k 9) (A : Mat E 3) (trace : ∀ x,algebraMap k E (dot l x)=(A*U x).trace) :
    let q : ℂ := Fintype.card k
    singleFT ψ (centered F Set.univ) l=hermitianDetFourier ψ A (1-q⁻¹) (-q⁻¹) := by
  intro q
  let f (x : Vec k 9) : HermitianResidue k E 3 := ⟨U x,by
    have mem : U x∈Set.range U := ⟨x,rfl⟩
    rw [pres.2.1] at mem
    exact mem.1 deg⟩
  have inj : Function.Injective f := fun _ _ h ↦ pres.1 (congrArg Subtype.val h)
  have surj : Function.Surjective f := by
    intro M
    have inside : M.val∈Set.range U := by rw [pres.2.1]; exact ⟨fun _ ↦ M.2,by simp⟩
    obtain ⟨x,hx⟩ := inside
    exact ⟨x,Subtype.ext hx⟩
  let e := Equiv.ofBijective f ⟨inj,surj⟩
  obtain ⟨c,nz,eval⟩ := pres.2.2.2
  have singular (x : Vec k 9) : MvPolynomial.eval x F=0 ↔ (U x).det=0 := by
    rw [←(algebraMap k E).injective.eq_iff,map_zero,eval,mul_eq_zero]
    exact or_iff_right nz
  unfold singleFT hermitianDetFourier
  rw [←Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change _=(if (U x).det=0 then 1-q⁻¹ else -q⁻¹)*ψ (hermitianBaseProjection k E (A*U x).trace)
  rw [←trace,hermitianBaseProjection_algebraMap]
  simp only [centered,Set.mem_univ,ite_true,singular]
  split_ifs <;> simp [q]

end DimensionGrowth
