/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitZeroSpectrum
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The centered singular-matrix correlation is reciprocal in shift and
trace frequency.  Its deviation from the same correlation with exchanged
arguments is supported on translates of the rank-one cone. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

def determinantSplitPair (ψ : AddChar k ℂ) (H A : Mat k 3) : ℂ :=
  ∑ X : Mat k 3,determinantSplitCentered (X+H)*determinantSplitCentered X*ψ ((A*X).trace)

def determinantSplitCorrection (X : Mat k 3) : ℂ :=
  let q : ℂ := Fintype.card k
  if X=0 then q^7-q^5 else if X.rank=1 then q^6-q^5 else 0

theorem determinantSplit_centered_neg (X : Mat k 3) :
    determinantSplitCentered (-X)=determinantSplitCentered X := by
  simp [determinantSplitCentered,Matrix.det_neg]

theorem determinantSplit_singleCorrection (ψ : AddChar k ℂ) (nt : ψ≠1) (X : Mat k 3) :
    determinantSplitSingle ψ X= -(Fintype.card k:ℂ)^4*determinantSplitCentered X+
      determinantSplitCorrection X := by
  let q : ℂ := Fintype.card k
  have nz : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have frac : q^4*q⁻¹=q^3 := by
    rw [show q^4=q^3*q by ring,mul_assoc,mul_inv_cancel₀ nz,mul_one]
  have zero : X=0 ↔ X.rank=0 := by rw [←determinantFrame_rankLtOne]; omega
  rw [determinantSplit_singleByRank ψ nt]
  change _= -q^4*((if X.det=0 then (1:ℂ) else 0)-q⁻¹)+
    (if X=0 then q^7-q^5 else if X.rank=1 then q^6-q^5 else 0)
  simp only [determinantSplit_singularRank,zero]
  have cap := X.rank_le_width
  interval_cases rk : X.rank <;> norm_num [neg_mul,mul_sub,frac] <;> dsimp only [q] at * <;> ring

/-- The two single transforms use the same additive character. Orthogonality
forces the two summation matrices to add to the negative of the shift. -/
theorem determinantSplit_pairReciprocity (ψ : AddChar k ℂ) (nt : ψ≠1) (H A : Mat k 3) :
    (Fintype.card k:ℂ)^9*determinantSplitPair ψ H A=
      ∑ Y : Mat k 3,determinantSplitSingle ψ (Y+A)*determinantSplitSingle ψ Y*ψ ((H*Y).trace) := by
  let q : ℂ := Fintype.card k
  let g := determinantSplitCentered (k:=k)
  have expand (Y : Mat k 3) :
      determinantSplitSingle ψ (Y+A)*determinantSplitSingle ψ Y*ψ ((H*Y).trace)=
        ∑ X : Mat k 3,∑ Z : Mat k 3,((g X*g Z)*ψ ((A*X).trace))*ψ ((Y*(X+Z+H)).trace) := by
    change (∑ X : Mat k 3,g X*ψ (((Y+A)*X).trace))*(∑ Z : Mat k 3,g Z*ψ ((Y*Z).trace))*_ = _
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Z _ ↦ ?_
    rw [add_mul,mul_add,mul_add,trace_add,trace_add,trace_add,trace_mul_comm H Y]
    simp only [AddChar.map_add_eq_mul]
    ring
  symm
  simp_rw [expand]
  rw [Finset.sum_comm]
  change _=q^9*∑ X : Mat k 3,g (X+H)*g X*ψ ((A*X).trace)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,determinantSplit_traceOrthogonality ψ nt]
  rw [Finset.sum_eq_single (-(X+H))]
  · rw [ite_eq_left (by abel : X+ -(X+H)+H=0),show g (-(X+H))=g (X+H) from determinantSplit_centered_neg _]
    dsimp only [q]
    ring
  · intro Z _ off
    have ne : X+Z+H≠0 := fun eq ↦ off (by linear_combination (norm:=abel) eq)
    rw [ite_eq_right ne,mul_zero]
  · simp

theorem determinantSplit_pairNormalize (ψ : AddChar k ℂ) (H A : Mat k 3) (unit : IsUnit H.det) :
    determinantSplitPair ψ H A=determinantSplitPair ψ 1 (A*H) := by
  let e : Mat k 3 ≃ Mat k 3 := {
    toFun := (H*·)
    invFun := (H⁻¹*·)
    left_inv X := by dsimp; rw [←mul_assoc,Matrix.nonsing_inv_mul _ unit,one_mul]
    right_inv X := by dsimp; rw [←mul_assoc,Matrix.mul_nonsing_inv _ unit,one_mul] }
  have scale (X : Mat k 3) : determinantSplitCentered (H*X)=determinantSplitCentered X := by
    simp [determinantSplitCentered,det_mul,unit.ne_zero]
  unfold determinantSplitPair
  rw [←Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  change determinantSplitCentered (H*X+H)*determinantSplitCentered (H*X)*ψ ((A*(H*X)).trace)=_
  rw [←show H*(X+1)=H*X+H by rw [mul_add,mul_one],scale,scale,Matrix.mul_assoc A H X]

omit [Fintype k] in
theorem determinantSplit_correctionSupport (X : Mat k 3) (rank : X.rank≤1) (other : (X+1).rank≤1) :
    False := by
  let f := (X+1).mulVecLin
  let g := (-X).mulVecLin
  have minus : g.range=X.mulVecLin.range := by
    have eq : g= -X.mulVecLin := by ext v; simp [g]
    rw [eq,LinearMap.range_neg]
  have sum : f+g=LinearMap.id := by
    ext v
    simp [f,g]
  have le := Submodule.finrank_mono (LinearMap.range_add_le f g)
  have bound := le.trans (Submodule.finrank_add_le_finrank_add_finrank f.range g.range)
  rw [sum,LinearMap.range_id,finrank_top,finrank_fin_fun,minus] at bound
  change 3≤finrank k (X+1).mulVecLin.range+finrank k X.mulVecLin.range at bound
  simp only [finrank_range_mulVecLin] at bound
  change 3≤(X+1).rank+X.rank at bound
  omega

theorem determinantSplit_correctionsDisjoint (X : Mat k 3) :
    determinantSplitCorrection (X+1)*determinantSplitCorrection X=0 := by
  have support (Y : Mat k 3) (hr : ¬Y.rank≤1) : determinantSplitCorrection Y=0 := by
    have nz : Y≠0 := fun eq ↦ hr (by simp [eq])
    simp [determinantSplitCorrection,nz,show Y.rank≠1 by omega]
  by_cases hr : X.rank≤1
  · rw [support _ (determinantSplit_correctionSupport X hr),zero_mul]
  · rw [support _ hr,mul_zero]

end DimensionGrowth
