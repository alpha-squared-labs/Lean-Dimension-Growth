/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitSingle
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedTrace

/-! The Fourier transform of the cone of split matrices of rank at
most one. A kernel plane detects every nonzero member exactly once.
At the zero matrix its excess multiplicity is q squared plus q. -/

public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

theorem determinantSplit_traceOrthogonality (ψ : AddChar k ℂ) (nt : ψ≠1) (H : Mat k 3) :
    (∑ A : Mat k 3,ψ ((A*H).trace))=if H=0 then (Fintype.card k:ℂ)^9 else 0 := by
  let f := matrixTraceFunctional H
  have zero : f=0 ↔ H=0 := by
    constructor
    · intro eq
      apply Matrix.ext_iff_trace_mul_right.mpr
      exact fun M ↦ (DFunLike.congr_fun eq M).trans (by simp)
    · rintro rfl
      exact LinearMap.ext fun X ↦ by simp [f,matrixTraceFunctional]
  have term (A : Mat k 3) : (A*H).trace=f A := trace_mul_comm A H
  simp_rw [term,sum_char_linear ψ nt,zero,Module.card_eq_pow_finrank (K:=k) (V:=Mat k 3)]
  simp [Module.finrank_matrix]

theorem determinantSplit_lowRankShell (ψ : AddChar k ℂ) (nt : ψ≠1) (A : Mat k 3) :
    let q : ℂ := Fintype.card k
    (∑ X : Mat k 3, if X.rank≤1 then ψ ((A*X).trace) else 0)=
      (determinantContainingFlags A.mulVecLin.range 2 : ℂ)*q^3-(q^2+q) := by
  intro q
  let val (X : Mat k 3) := ψ ((A*X).trace)
  let B := Submodule k (Vec k 3)
  have zero (X : Mat k 3) : X=0 ↔ X.rank=0 := by
    rw [←determinantFrame_rankLtOne]
    omega
  have detect (X : Mat k 3) : (if X.rank≤1 then val X else 0)=
      (∑ W : B,if finrank k W=2 ∧ W≤X.mulVecLin.ker then val X else 0)-
        (if X=0 then (q^2+q)*val X else 0) := by
    have count : (∑ W : B,if finrank k W=2 ∧ W≤X.mulVecLin.ker then val X else 0)=
        (determinantKernelFlags X.mulVecLin.ker 2 : ℂ)*val X := by
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,determinantKernelFlags,Nat.card_eq_fintype_card,Fintype.card_subtype]
    rw [count,determinantKernelFlags_planes]
    have dim := X.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,finrank_fin_fun] at dim
    have cap := X.rank_le_width
    by_cases z : X=0
    · have kernel : finrank k X.mulVecLin.ker=3 := by have := (zero X).mp z; omega
      simp only [kernel,z,rank_zero,Nat.zero_le,ite_true,show ¬(3:ℕ)<2 by decide,show (3:ℕ)≠2 by decide,ite_false,
        Nat.cast_add,Nat.cast_one,Nat.cast_pow,q]
      ring
    have positive : X.rank≠0 := fun eq ↦ z ((zero X).mpr eq)
    by_cases one : X.rank=1
    · have kernel : finrank k X.mulVecLin.ker=2 := by omega
      simp [z,one,kernel]
    · have kernel : finrank k X.mulVecLin.ker<2 := by omega
      simp [z,show ¬X.rank≤1 by omega,kernel]
  change (∑ X : Mat k 3,if X.rank≤1 then val X else 0)=_
  simp_rw [detect]
  rw [Finset.sum_sub_distrib,Finset.sum_comm]
  have freq (W : B) :
      (∑ X : Mat k 3,if finrank k W=2 ∧ W≤X.mulVecLin.ker then val X else 0)=
        (if finrank k W=2 ∧ A.mulVecLin.range≤W then (1:ℂ) else 0)*q^3 := by
    by_cases two : finrank k W=2
    · simp only [two,true_and,val,determinantSplit_singleKernel ψ nt]
      split_ifs <;> simp [q]
    · simp [two]
  simp_rw [freq]
  rw [←Finset.sum_mul]
  simp only [Finset.sum_boole,determinantContainingFlags,Nat.card_eq_fintype_card,Fintype.card_subtype,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,val,mul_zero,trace_zero,AddChar.map_zero_eq_one,mul_one]
  rfl

end DimensionGrowth
