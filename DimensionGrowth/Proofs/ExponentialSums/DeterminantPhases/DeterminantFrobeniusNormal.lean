/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantFrobeniusCoordinates
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedTrace
import Mathlib.Data.Matrix.Basis

/-! An invariant trace hyperplane has a fixed normal of its original
rank. This includes the zero normal of the full matrix space. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k L : Type} [Field k] [Fintype k] [Field L] [Algebra k L]

theorem determinantField_frobeniusTrace (twist : Bool) (N A : Mat L 3) :
    (determinantFieldFrobenius k twist N*determinantFieldFrobenius k twist A).trace=(N*A).trace^Fintype.card k := by
  let f := FiniteField.frobeniusAlgHom k L
  let F : Mat L 3 →+* Mat L 3 := f.toRingHom.mapMatrix
  have tr (M : Mat L 3) : (F M).trace=f M.trace := by simp [F,Matrix.trace,Matrix.diag,RingHom.mapMatrix_apply,Matrix.map_apply]
  cases twist with
  | false =>
    change (F N*F A).trace=f (N*A).trace
    rw [←map_mul,tr]
  | true =>
    change ((F N)ᵀ*(F A)ᵀ).trace=f (N*A).trace
    rw [←transpose_mul,trace_transpose,trace_mul_comm (F A) (F N),←map_mul,tr]

theorem determinantField_frobeniusSmul (twist : Bool) (c : L) (M : Mat L 3) :
    determinantFieldFrobenius k twist (c • M)=c^Fintype.card k • determinantFieldFrobenius k twist M := by
  ext i j
  cases twist <;> exact mul_pow .. 

/-- Inclusion of trace kernels makes the second matrix a scalar multiple
of the first. Testing against the matrix units identifies the scalar. -/
theorem determinantField_traceNormal {F : Type} [Field F] (N D : Mat F 3) (nz : N≠0)
    (ann : ∀ M : Mat F 3,(N*M).trace=0 → (D*M).trace=0) : ∃ c : F,D=c • N := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp nz
  obtain ⟨j,n⟩ := Function.ne_iff.mp h
  change N i j≠0 at n
  let P := Matrix.single j i (N i j)⁻¹
  have pivot : (N*P).trace=1 := by simp [P,trace_mul_single,n]
  let c := (D*P).trace
  refine ⟨c,Matrix.ext_iff_trace_mul_right.mpr fun M ↦ ?_⟩
  have mem : (N*(M-(N*M).trace • P)).trace=0 := by rw [mul_sub,trace_sub,Matrix.mul_smul,trace_smul,pivot]; simp
  have zero := ann _ mem
  rw [mul_sub,trace_sub,Matrix.mul_smul,trace_smul] at zero
  rw [Matrix.smul_mul,trace_smul]
  change (D*M).trace=c*(N*M).trace
  exact (sub_eq_zero.mp zero).trans (mul_comm _ _)

theorem determinantField_fixedNormal [IsAlgClosed L] (twist : Bool) (N : Mat L 3)
    (ann : ∀ M : Mat L 3,(N*M).trace=0 → (determinantFieldFrobenius k twist N*M).trace=0) :
    ∃ a : L,a≠0 ∧ determinantFieldFrobenius k twist (a • N)=a • N := by
  let q := Fintype.card k
  by_cases zero : N=0
  · refine ⟨1,one_ne_zero,?_⟩
    ext i j
    cases twist <;> simp [determinantFieldFrobenius,zero,Matrix.map_apply,zero_pow Fintype.card_pos.ne']
  obtain ⟨c,line⟩ := determinantField_traceNormal N (determinantFieldFrobenius k twist N) zero ann
  have cn : c≠0 := by
    rintro rfl
    rw [zero_smul] at line
    apply zero
    ext i j
    cases twist with
    | false => exact eq_zero_of_pow_eq_zero (congrFun (congrFun line i) j : N i j^q=0)
    | true => exact eq_zero_of_pow_eq_zero (congrFun (congrFun line j) i : N i j^q=0)
  have large : 1<q := Fintype.one_lt_card
  obtain ⟨a,root⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (show 0<q-1 by omega)
  have an : a≠0 := by
    rintro rfl
    exact (inv_ne_zero cn) (root.symm.trans (zero_pow (by omega)))
  have factor : a^q*c=a := calc
    _ = a*(a^(q-1)*c) := by rw [←mul_assoc,←pow_succ',show q-1+1=q by omega]
    _ = a := by rw [root,inv_mul_cancel₀ cn,mul_one]
  exact ⟨a,an,by rw [determinantField_frobeniusSmul,line,smul_smul,factor]⟩

end DimensionGrowth
