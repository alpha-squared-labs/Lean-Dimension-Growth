/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitPairErrors
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantSectionRankOne
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence

/-! For a rank-two shift the restriction of the translated determinant
to the rank-one cone is its cofactor trace functional. Its centered
Fourier sum reduces to a scalar pencil through the frequency matrix. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

omit [Fintype k] in
theorem determinantSplit_rankOneUpdate (T X : Mat k 3) (low : X.rank≤1) :
    (X+T).det=T.det+(T.adjugate*X).trace := by
  obtain ⟨_,u,v,_,rfl⟩ := determinantRankOne_normalized X low
  simp [Matrix.adjugate_fin_three,Matrix.det_fin_three,vecMulVec,Matrix.mul_apply,
    Matrix.trace,Matrix.diag,Fin.sum_univ_three]
  ring

omit [Fintype k] in
theorem determinantSplit_adjugateRankTwo (T : Mat k 3) (rk : T.rank=2) : T.adjugate.rank=1 := by
  have nz : T.adjugate≠0 := fun z ↦ by have := (determinantField_adjugateZero T).mp z; omega
  have pos : 1≤T.adjugate.rank := Nat.le_of_not_gt (fun lt ↦ nz ((determinantFrame_rankLtOne _).mp lt))
  have le := Matrix.rank_mul_ge T T.adjugate
  rw [mul_adjugate,(determinantSplit_singularRank _).mpr (by omega),zero_smul,rank_zero,Fintype.card_fin,rk] at le
  omega

theorem determinantSplit_mixedRankTwo (ψ : AddChar k ℂ) (nt : ψ≠1) (T A : Mat k 3) (rk : T.rank=2) :
    let q : ℂ := Fintype.card k
    determinantSplitMixedAt ψ T A=q^6*(q-1)*(q*
      (∑ s : k,if s=0 then (0:ℂ) else (determinantContainingFlags (A+s • T.adjugate).mulVecLin.range 2:ℂ))-(q-1)) := by
  intro q
  let N (s : k) : ℂ := determinantContainingFlags (A+s • T.adjugate).mulVecLin.range 2
  let S := ∑ s : k,if s=0 then (0:ℂ) else N s
  let a := q^6-q^5
  let b := q^7-q^6
  let val (X : Mat k 3) := ψ ((A*X).trace)
  have nz : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have det : T.det=0 := (determinantSplit_singularRank _).mpr (by omega)
  have phase (s : k) (X : Mat k 3) :
      ψ (((A+s • T.adjugate)*X).trace)=ψ (s*(T.adjugate*X).trace)*val X := by
    rw [add_mul,Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul,AddChar.map_add_eq_mul,mul_comm]
  have scalar (d : k) : (∑ s : k,if s=0 then (0:ℂ) else ψ (s*d))=
      q*((if d=0 then 1 else 0)-q⁻¹) := by
    have mod (s : k) : (if s=0 then (0:ℂ) else ψ (s*d))=ψ (s*d)-(if s=0 then 1 else 0) := by
      by_cases eq : s=0 <;> simp [eq]
    simp_rw [mod,Finset.sum_sub_distrib,AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one nt)]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Nat.cast_ite,Nat.cast_zero]
    dsimp only [q] at *
    split_ifs <;> field_simp
    ring
  have point (X : Mat k 3) : q*(determinantSplitCorrection X*determinantSplitCentered (X+T)*val X)=
      a*(∑ s : k,if s=0 then (0:ℂ) else (if X.rank≤1 then ψ (((A+s • T.adjugate)*X).trace) else 0))+
        (if X=0 then b*(q-1) else 0) := by
    rw [determinantSplit_lowCorrection]
    by_cases low : X.rank≤1
    · simp only [low,ite_true,phase]
      have separate (s : k) : (if s=0 then (0:ℂ) else ψ (s*(T.adjugate*X).trace)*val X)=
          (if s=0 then 0 else ψ (s*(T.adjugate*X).trace))*val X := by split_ifs <;> simp
      simp_rw [separate,←Finset.sum_mul,scalar]
      have status : determinantSplitCentered (X+T)=(if (T.adjugate*X).trace=0 then 1 else 0)-q⁻¹ := by
        simp only [determinantSplitCentered,determinantSplit_rankOneUpdate T X low,det,zero_add,q]
      rw [status]
      by_cases zero : X=0
      · simp [zero,val,a,b,q]
        field_simp
        ring
      · simp only [zero,ite_false,add_zero,a,q]
        ring
    · have z : X≠0 := fun eq ↦ low (by simp [eq])
      simp [low,z]
  have card : (∑ s : k,(if s=0 then (0:ℂ) else 1))=q-1 := by
    have term (s : k) : (if s=0 then (0:ℂ) else 1)=1-(if s=0 then 1 else 0) := by split_ifs <;> simp
    simp_rw [term,Finset.sum_sub_distrib]
    simp [q]
  have shell (s : k) :
      (∑ X : Mat k 3,if s=0 then (0:ℂ) else (if X.rank≤1 then ψ (((A+s • T.adjugate)*X).trace) else 0))=
        (if s=0 then 0 else N s)*q^3-(if s=0 then 0 else 1)*(q^2+q) := by
    by_cases zero : s=0
    · simp [zero]
    · simp only [zero,ite_false,one_mul,N,q,determinantSplit_lowRankShell ψ nt]
  apply mul_left_cancel₀ nz
  change q*(∑ X : Mat k 3,determinantSplitCorrection X*determinantSplitCentered (X+T)*val X)=_
  rw [Finset.mul_sum]
  simp_rw [point,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun (X : Mat k 3) (s : k) ↦ if s=0 then (0:ℂ) else
    if X.rank≤1 then ψ (((A+s • T.adjugate)*X).trace) else 0)]
  simp_rw [shell,Finset.sum_sub_distrib,←Finset.sum_mul,card]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change a*(S*q^3-(q-1)*(q^2+q))+b*(q-1)=q*(q^6*(q-1)*(q*S-(q-1)))
  dsimp only [a,b]
  ring

end DimensionGrowth
