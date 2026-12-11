/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitReciprocity
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitTraceSlice
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence

/-! Exact correlation for simultaneous full-rank shift and frequency.
Reciprocity reduces the normalized pair to two trace slices of the
rank-one cone, with an explicit phase and an explicit constant. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

def determinantSplitMixed (ψ : AddChar k ℂ) (T : Mat k 3) : ℂ :=
  ∑ X : Mat k 3,determinantSplitCorrection X*determinantSplitCentered (X+1)*ψ ((T*X).trace)

theorem determinantSplit_correction_neg (X : Mat k 3) :
    determinantSplitCorrection (-X)=determinantSplitCorrection X := by
  have negLin : (-X).mulVecLin= -X.mulVecLin := by ext v; simp
  have rank : (-X).rank=X.rank := by
    rw [←finrank_range_mulVecLin,negLin,LinearMap.range_neg,finrank_range_mulVecLin]
  simp only [determinantSplitCorrection,rank,neg_eq_zero]

theorem determinantSplit_mixedReflect (ψ : AddChar k ℂ) (T : Mat k 3) :
    (∑ X : Mat k 3,determinantSplitCorrection (X+1)*determinantSplitCentered X*ψ ((T*X).trace))=
      ψ (-T.trace)*determinantSplitMixed ψ⁻¹ T := by
  let e : Mat k 3 ≃ Mat k 3 := {
    toFun := fun X ↦ -(X+1)
    invFun := fun X ↦ -(X+1)
    left_inv X := by dsimp; abel
    right_inv X := by dsimp; abel }
  rw [←Equiv.sum_comp e]
  unfold determinantSplitMixed
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  change determinantSplitCorrection (-(X+1)+1)*determinantSplitCentered (-(X+1))*
    ψ ((T* -(X+1)).trace)=_
  rw [show -(X+1)+1= -X by abel,determinantSplit_correction_neg,determinantSplit_centered_neg,
    Matrix.mul_neg,trace_neg,mul_add,mul_one,trace_add,
    show -((T*X).trace+T.trace)= -T.trace+ -((T*X).trace) by abel,AddChar.map_add_eq_mul,AddChar.inv_apply]
  ring

theorem determinantSplit_mixedSlice (ψ : AddChar k ℂ) (nt : ψ≠1) (T : Mat k 3) (unit : IsUnit T.det) :
    let q : ℂ := Fintype.card k
    determinantSplitMixed ψ T=(q^6-q^5)*determinantSplitRankOneSlice ψ T+q^6*(q-1) := by
  intro q
  have nz : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have full : T.rank=3 := by
    have := mt (determinantSplit_singularRank T).mpr unit.ne_zero
    have := T.rank_le_width
    omega
  have shell := determinantSplit_rankOneShell ψ nt T
  rw [determinantContainingFlags_planes,finrank_range_mulVecLin,full] at shell
  norm_num at shell
  let val (X : Mat k 3) := ψ ((T*X).trace)
  have point (X : Mat k 3) :
      determinantSplitCorrection X*determinantSplitCentered (X+1)*val X=
        (q^6-q^5)*(if X.rank=1 ∧ (X+1).det=0 then val X else 0)-
        ((q^6-q^5)*q⁻¹)*(if X.rank=1 then val X else 0)-
        (if X=0 then (q^7-q^5)*q⁻¹ else 0) := by
    by_cases z : X=0
    · simp [z,q,determinantSplitCorrection,determinantSplitCentered,val]
    simp only [determinantSplitCorrection,determinantSplitCentered,z,ite_false,sub_zero]
    dsimp only [q]
    split_ifs <;> simp_all
    ring
  change (∑ X : Mat k 3,determinantSplitCorrection X*determinantSplitCentered (X+1)*val X)=_
  simp_rw [point,Finset.sum_sub_distrib,←Finset.mul_sum]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,val,shell]
  change (q^6-q^5)*determinantSplitRankOneSlice ψ T-((q^6-q^5)*q⁻¹)* _-_=_
  dsimp only [q] at *
  field_simp
  ring

/-- The reciprocal spectrum has the same main term after multiplying the
matrix variable by the invertible shift. The low-rank corrections have
disjoint supports because the normalized shift is the identity. -/
theorem determinantSplit_unitPairFormula (ψ : AddChar k ℂ) (nt : ψ≠1) (T : Mat k 3) (unit : IsUnit T.det) :
    let q : ℂ := Fintype.card k
    determinantSplitPair ψ 1 T=
      -q*(determinantSplitRankOneSlice ψ T+ψ (-T.trace)*determinantSplitRankOneSlice ψ⁻¹ T)-
      q^2*(1+ψ (-T.trace)) := by
  intro q
  let g := determinantSplitCentered (k:=k)
  let L := determinantSplitCorrection (k:=k)
  let val (X : Mat k 3) := ψ ((T*X).trace)
  have point (X : Mat k 3) :
      determinantSplitSingle ψ (X+1)*determinantSplitSingle ψ X*val X=
        q^8*(g (X+1)*g X*val X)-q^4*(L X*g (X+1)*val X+L (X+1)*g X*val X) := by
    simp only [determinantSplit_singleCorrection ψ nt,g,L,q]
    linear_combination val X*determinantSplit_correctionsDisjoint X
  have core := determinantSplit_pairReciprocity ψ nt T 1
  rw [determinantSplit_pairNormalize ψ T 1 unit,one_mul] at core
  change q^9*determinantSplitPair ψ 1 T=
    ∑ X : Mat k 3,determinantSplitSingle ψ (X+1)*determinantSplitSingle ψ X*val X at core
  simp_rw [point,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_add_distrib] at core
  change q^9*determinantSplitPair ψ 1 T=q^8*determinantSplitPair ψ 1 T-
    q^4*(determinantSplitMixed ψ T+_) at core
  rw [show (∑ X : Mat k 3,L (X+1)*g X*val X)=ψ (-T.trace)*determinantSplitMixed ψ⁻¹ T from
    determinantSplit_mixedReflect ψ T,determinantSplit_mixedSlice ψ nt T unit,
    determinantSplit_mixedSlice ψ⁻¹ (inv_ne_one.mpr nt) T unit] at core
  have nz : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ne : q≠1 := by
    dsimp only [q]
    exact_mod_cast (Fintype.one_lt_card (α:=k)).ne'
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 8 nz) (sub_ne_zero.mpr ne))
  dsimp only [q] at *
  linear_combination core

end DimensionGrowth
