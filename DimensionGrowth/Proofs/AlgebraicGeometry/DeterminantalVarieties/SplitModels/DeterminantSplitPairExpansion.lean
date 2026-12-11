/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitEigenBounds
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence

/-! The reciprocal expansion at arbitrary split shifts separates a
mixed term and the intersection of two translated low-rank cones. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

def determinantSplitMixedAt (ψ : AddChar k ℂ) (H A : Mat k 3) : ℂ :=
  ∑ X : Mat k 3,determinantSplitCorrection X*determinantSplitCentered (X+H)*ψ ((A*X).trace)

def determinantSplitIntersection (ψ : AddChar k ℂ) (H A : Mat k 3) : ℂ :=
  ∑ X : Mat k 3,determinantSplitCorrection (X+H)*determinantSplitCorrection X*ψ ((A*X).trace)

theorem determinantSplit_pairExpansion (ψ : AddChar k ℂ) (nt : ψ≠1) (H A : Mat k 3) :
    let q : ℂ := Fintype.card k
    q^9*determinantSplitPair ψ H A=q^8*determinantSplitPair ψ A H-
      q^4*(determinantSplitMixedAt ψ A H+ψ (-(H*A).trace)*determinantSplitMixedAt ψ⁻¹ A H)+
      determinantSplitIntersection ψ A H := by
  intro q
  let g := determinantSplitCentered (k:=k)
  let L := determinantSplitCorrection (k:=k)
  let val (X : Mat k 3) := ψ ((H*X).trace)
  have point (X : Mat k 3) :
      determinantSplitSingle ψ (X+A)*determinantSplitSingle ψ X*val X=
        q^8*(g (X+A)*g X*val X)-q^4*(L X*g (X+A)*val X+L (X+A)*g X*val X)+
        L (X+A)*L X*val X := by
    simp only [determinantSplit_singleCorrection ψ nt,g,L,q]
    ring
  let e : Mat k 3 ≃ Mat k 3 := {
    toFun := fun X ↦ -(X+A)
    invFun := fun X ↦ -(X+A)
    left_inv X := by dsimp; abel
    right_inv X := by dsimp; abel }
  have reflect : (∑ X : Mat k 3,L (X+A)*g X*val X)=ψ (-(H*A).trace)*determinantSplitMixedAt ψ⁻¹ A H := by
    rw [←Equiv.sum_comp e,determinantSplitMixedAt,Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    change determinantSplitCorrection (-(X+A)+A)*determinantSplitCentered (-(X+A))*
      ψ ((H* -(X+A)).trace)=_
    rw [show -(X+A)+A= -X by abel,determinantSplit_correction_neg,determinantSplit_centered_neg,
      Matrix.mul_neg,trace_neg,mul_add,trace_add,
      show -((H*X).trace+(H*A).trace)= -(H*A).trace+ -((H*X).trace) by abel,AddChar.map_add_eq_mul,AddChar.inv_apply]
    ring
  rw [determinantSplit_pairReciprocity ψ nt H A]
  change (∑ X : Mat k 3,determinantSplitSingle ψ (X+A)*determinantSplitSingle ψ X*val X)=_
  simp_rw [point,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_add_distrib,reflect]
  rfl

omit [Fintype k] in
theorem determinantSplit_rankAdd (X Y : Mat k 3) : (X+Y).rank≤X.rank+Y.rank := by
  have bound := (Submodule.finrank_mono (LinearMap.range_add_le X.mulVecLin Y.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank X.mulVecLin.range Y.mulVecLin.range)
  rw [←Matrix.mulVecLin_add] at bound
  simpa only [finrank_range_mulVecLin] using bound

theorem determinantSplit_lowCorrection (X : Mat k 3) :
    let q : ℂ := Fintype.card k
    determinantSplitCorrection X=
      (if X.rank≤1 then q^6-q^5 else 0)+(if X=0 then q^7-q^6 else 0) := by
  intro q
  by_cases z : X=0
  · simp [z,determinantSplitCorrection,q]
  have pos : 1≤X.rank := Nat.le_of_not_gt (fun lt ↦ z ((determinantFrame_rankLtOne X).mp lt))
  simp only [determinantSplitCorrection,z,ite_false,add_zero,show X.rank≤1 ↔ X.rank=1 by omega,q]

theorem determinantSplit_mixedRankOne (ψ : AddChar k ℂ) (nt : ψ≠1) (H A : Mat k 3) (rk : H.rank=1) :
    let q : ℂ := Fintype.card k
    determinantSplitMixedAt ψ H A=(1-q⁻¹)*((q^6-q^5)*
      ((determinantContainingFlags A.mulVecLin.range 2:ℂ)*q^3-(q^2+q))+(q^7-q^6)) := by
  intro q
  let val (X : Mat k 3) := ψ ((A*X).trace)
  have point (X : Mat k 3) : determinantSplitCorrection X*determinantSplitCentered (X+H)*val X=
      (1-q⁻¹)*((q^6-q^5)*(if X.rank≤1 then val X else 0)+(if X=0 then q^7-q^6 else 0)) := by
    rw [determinantSplit_lowCorrection]
    by_cases low : X.rank≤1
    · have det : (X+H).det=0 := (determinantSplit_singularRank _).mpr (by
        have := determinantSplit_rankAdd X H
        omega)
      have g : determinantSplitCentered (X+H)=1-q⁻¹ := by simp only [determinantSplitCentered,det,ite_true,q]
      by_cases z : X=0
      · rw [g]
        simp [z,val,q]
        ring
      · simp only [g,low,ite_true,z,ite_false,add_zero,q]
        ring
    · have nz : X≠0 := fun z ↦ low (by simp [z])
      simp [low,nz]
  change (∑ X : Mat k 3,determinantSplitCorrection X*determinantSplitCentered (X+H)*val X)=_
  simp_rw [point,←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum]
  simp only [val,Finset.sum_ite_eq',Finset.mem_univ,ite_true,determinantSplit_lowRankShell ψ nt,q]

theorem determinantSplit_mixedRankOneValue (ψ : AddChar k ℂ) (nt : ψ≠1) (H A : Mat k 3) (rk : H.rank=1) :
    let q : ℂ := Fintype.card k
    determinantSplitMixedAt ψ H A=q^6*(q-1)^2*((determinantContainingFlags A.mulVecLin.range 2:ℂ)*q-1) := by
  intro q
  rw [determinantSplit_mixedRankOne ψ nt H A rk]
  dsimp only [q]
  have nz : (Fintype.card k:ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp
  ring

/-- The same trace slice used at invertible frequencies also gives the
mixed term at the identity shift for singular frequencies. -/
theorem determinantSplit_mixedAllSlices (ψ : AddChar k ℂ) (nt : ψ≠1) (T : Mat k 3) :
    let q : ℂ := Fintype.card k
    let a := q^6-q^5
    determinantSplitMixedAt ψ 1 T=a*determinantSplitRankOneSlice ψ T+q^6*(q-1)-
      q^2*a*(determinantContainingFlags T.mulVecLin.range 2:ℂ) := by
  intro q a
  have nz : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let val (X : Mat k 3) := ψ ((T*X).trace)
  have point (X : Mat k 3) :
      determinantSplitCorrection X*determinantSplitCentered (X+1)*val X=
        a*(if X.rank=1 ∧ (X+1).det=0 then val X else 0)-
        (a*q⁻¹)*(if X.rank=1 then val X else 0)-
        (if X=0 then (q^7-q^5)*q⁻¹ else 0) := by
    by_cases z : X=0
    · simp [z,q,determinantSplitCorrection,determinantSplitCentered,val]
    simp only [determinantSplitCorrection,determinantSplitCentered,z,ite_false,sub_zero]
    dsimp only [q,a]
    split_ifs <;> simp_all
    ring
  change (∑ X : Mat k 3,determinantSplitCorrection X*determinantSplitCentered (X+1)*val X)=_
  simp_rw [point,Finset.sum_sub_distrib,←Finset.mul_sum]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,val,determinantSplit_rankOneShell ψ nt]
  change a*determinantSplitRankOneSlice ψ T-(a*q⁻¹)*_-_=_
  dsimp only [q,a] at *
  field_simp
  ring

end DimensionGrowth
