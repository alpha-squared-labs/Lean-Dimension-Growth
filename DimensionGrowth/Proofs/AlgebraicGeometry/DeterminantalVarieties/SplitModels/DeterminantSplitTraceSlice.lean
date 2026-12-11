/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitZeroSpectrum
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOneTraceSection
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! On the rank-one cone the equation det(1+X)=0 is the single
affine trace condition tr X=-1. Scalar Fourier inversion expresses
its transform by the dimensions of the rational eigenspaces. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

def determinantSplitRankOneSlice (ψ : AddChar k ℂ) (T : Mat k 3) : ℂ :=
  ∑ X : Mat k 3,if X.rank=1 ∧ (X+1).det=0 then ψ ((T*X).trace) else 0

omit [Fintype k] in
theorem determinantSplit_rankOneDet (X : Mat k 3) (rank : X.rank≤1) :
    (X+1).det=1+X.trace := by
  obtain ⟨_,u,v,_,rfl⟩ := determinantRankOne_normalized X rank
  rw [add_comm,trace_vecMulVec,vecMulVec_eq Unit,det_one_add_replicateCol_mul_replicateRow,dotProduct_comm]

theorem determinantSplit_rankOneShell (ψ : AddChar k ℂ) (nt : ψ≠1) (T : Mat k 3) :
    let q : ℂ := Fintype.card k
    (∑ X : Mat k 3,if X.rank=1 then ψ ((T*X).trace) else 0)=
      (determinantContainingFlags T.mulVecLin.range 2:ℂ)*q^3-(q^2+q+1) := by
  intro q
  have point (X : Mat k 3) :
      (if X.rank≤1 then ψ ((T*X).trace) else 0)=
        (if X.rank=1 then ψ ((T*X).trace) else 0)+(if X=0 then (1:ℂ) else 0) := by
    by_cases z : X=0
    · simp [z]
    have pos : 1≤X.rank := by
      by_contra! lt
      exact z ((determinantFrame_rankLtOne X).mp lt)
    simp only [z,ite_false,add_zero,show X.rank≤1 ↔ X.rank=1 by omega]
  have eq := determinantSplit_lowRankShell ψ nt T
  simp_rw [point,Finset.sum_add_distrib] at eq
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at eq
  dsimp only [q]
  linear_combination eq

/-- Only eigenvalues over the entry field contribute. At an eigenvalue
the multiplicity is the number of projective lines in its left eigenspace. -/
theorem determinantSplit_rankOneSliceSpectrum (ψ : AddChar k ℂ) (nt : ψ≠1) (T : Mat k 3) :
    let q : ℂ := Fintype.card k
    determinantSplitRankOneSlice ψ T=q^2*∑ s : k,ψ (-s)*
      (determinantContainingFlags (T-s • 1).mulVecLin.range 2:ℂ) := by
  intro q
  have nz : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have scalar (a : k) : (∑ s : k,ψ (s*a))=if a=0 then q else 0 := by
    simpa only [q,Nat.cast_ite,Nat.cast_zero] using AddChar.sum_mulShift a (AddChar.IsPrimitive.of_ne_one nt)
  have phase (s : k) (X : Mat k 3) : ψ (s*(-(1+X.trace)))*ψ ((T*X).trace)=
      ψ (-s)*ψ (((T-s • 1)*X).trace) := by
    simp only [sub_mul,Matrix.smul_mul,one_mul,trace_sub,trace_smul,smul_eq_mul,←AddChar.map_add_eq_mul]
    congr 1
    ring
  have point (X : Mat k 3) :
      q*(if X.rank=1 ∧ (X+1).det=0 then ψ ((T*X).trace) else 0)=
        ∑ s : k,ψ (-s)*(if X.rank=1 then ψ (((T-s • 1)*X).trace) else 0) := by
    by_cases rk : X.rank=1
    · simp only [rk,true_and,ite_true,determinantSplit_rankOneDet _ rk.le,←phase,←Finset.sum_mul,scalar,
        neg_eq_zero]
      split_ifs <;> simp
    · simp [rk]
  have all : (∑ s : k,ψ (-s))=0 := by
    simpa only [←AddChar.inv_apply] using AddChar.sum_eq_zero_of_ne_one (inv_ne_one.mpr nt)
  apply mul_left_cancel₀ nz
  change q*(∑ X : Mat k 3,if X.rank=1 ∧ (X+1).det=0 then ψ ((T*X).trace) else 0)=_
  rw [Finset.mul_sum]
  simp_rw [point]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,determinantSplit_rankOneShell ψ nt,mul_sub,←mul_assoc,
    Finset.sum_sub_distrib,←Finset.sum_mul,all,zero_mul,sub_zero]
  dsimp only [q]
  ring

end DimensionGrowth
