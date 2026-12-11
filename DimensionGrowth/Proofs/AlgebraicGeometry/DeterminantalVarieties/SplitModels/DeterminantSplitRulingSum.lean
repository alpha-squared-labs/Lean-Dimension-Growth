/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitPairExpansion
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOnePencils
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOneAxes

/-! Two rank-one cones translated by a rank-one tensor meet along its
two rulings. Their trace-character sum is an inclusion-exclusion
formula with one term for each ruling and one for their common line. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

private theorem sum_image_char {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β)
    (inj : Function.Injective f) (w : β → ℂ) :
    (∑ X : β,if ∃ v : α,X=f v then w X else 0)=∑ v : α,w (f v) := by
  rw [←Finset.sum_filter]
  have eq : Finset.univ.filter (fun X : β ↦ ∃ v : α,X=f v)=Finset.univ.image f := by
    ext X
    simp [eq_comm]
  rw [eq,Finset.sum_image (fun _ _ _ _ h ↦ inj h)]

theorem determinantSplit_rankOneRulings (ψ : AddChar k ℂ) (nt : ψ≠1) (A : Mat k 3)
    (u v : Vec k 3) (nu : u≠0) (nv : v≠0) :
    let H := vecMulVec u v
    let q : ℂ := Fintype.card k
    (∑ X : Mat k 3,if X.rank≤1 ∧ (X+H).rank≤1 then ψ ((A*X).trace) else 0)=
      (if A *ᵥ u=0 then q^3 else 0)+(if Aᵀ *ᵥ v=0 then q^3 else 0)-
      (if (A*H).trace=0 then q else 0) := by
  intro H q
  let col (X : Mat k 3) := ∃ w : Vec k 3,X=vecMulVec u w
  let row (X : Mat k 3) := ∃ w : Vec k 3,X=vecMulVec w v
  let line (X : Mat k 3) := ∃ c : k,X=c • H
  let val (X : Mat k 3) := ψ ((A*X).trace)
  have unite (X : Mat k 3) : X.rank≤1 ∧ (X+H).rank≤1 ↔ col X ∨ row X := by
    refine ⟨fun h ↦ determinantRankOne_pencil X u v nu nv h.1 h.2,?_⟩
    rintro (⟨w,rfl⟩|⟨w,rfl⟩)
    · rw [show vecMulVec u w+H=vecMulVec u (w+v) from (vecMulVec_add ..).symm]
      exact ⟨rank_vecMulVec_le ..,rank_vecMulVec_le ..⟩
    · rw [show vecMulVec w v+H=vecMulVec (w+u) v from (add_vecMulVec ..).symm]
      exact ⟨rank_vecMulVec_le ..,rank_vecMulVec_le ..⟩
  have cross (X : Mat k 3) : line X ↔ col X ∧ row X := by
    refine ⟨?_,fun h ↦ determinantField_tensorCrossing nu h.1 h.2⟩
    rintro ⟨c,rfl⟩
    exact ⟨⟨c • v,(vecMulVec_smul ..).symm⟩,⟨c • u,(smul_vecMulVec ..).symm⟩⟩
  have point (X : Mat k 3) :
      (if X.rank≤1 ∧ (X+H).rank≤1 then val X else 0)=
        (if col X then val X else 0)+(if row X then val X else 0)-(if line X then val X else 0) := by
    simp only [unite,cross]
    by_cases c : col X <;> by_cases r : row X <;> simp [c,r]
  have ci : Function.Injective (vecMulVec u : Vec k 3 → Mat k 3) := by
    intro x y eq
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nu
    exact funext fun j ↦ mul_left_cancel₀ hi (congrFun (congrFun eq i) j)
  have ri : Function.Injective (fun x : Vec k 3 ↦ vecMulVec x v) := by
    intro x y eq
    obtain ⟨j,hj⟩ := Function.ne_iff.mp nv
    exact funext fun i ↦ mul_right_cancel₀ hj (congrFun (congrFun eq i) j)
  have one : H≠0 := determinantField_tensorNeZero nu nv
  have csum : (∑ X : Mat k 3,if col X then val X else 0)=if A *ᵥ u=0 then q^3 else 0 := by
    rw [show (∑ X : Mat k 3,if col X then val X else 0)=∑ w : Vec k 3,val (vecMulVec u w) from sum_image_char _ ci val]
    simp only [val,mul_vecMulVec,trace_vecMulVec]
    exact sum_char_dot ψ nt _
  have rsum : (∑ X : Mat k 3,if row X then val X else 0)=if Aᵀ *ᵥ v=0 then q^3 else 0 := by
    rw [show (∑ X : Mat k 3,if row X then val X else 0)=∑ w : Vec k 3,val (vecMulVec w v) from sum_image_char _ ri val]
    have phase (w : Vec k 3) : (A*vecMulVec w v).trace=dot (Aᵀ *ᵥ v) w := by
      rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,←dotProduct_transpose_mulVec,dotProduct_comm]
      rfl
    simp only [val,phase,sum_char_dot ψ nt,q]
  have lsum : (∑ X : Mat k 3,if line X then val X else 0)=if (A*H).trace=0 then q else 0 := by
    rw [show (∑ X : Mat k 3,if line X then val X else 0)=∑ c : k,val (c • H) from
      sum_image_char _ (smul_left_injective k one) val]
    simp only [val,Matrix.mul_smul,trace_smul,smul_eq_mul,AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one nt),
      Nat.cast_ite,Nat.cast_zero,q]
  change (∑ X : Mat k 3,if X.rank≤1 ∧ (X+H).rank≤1 then val X else 0)=_
  simp_rw [point,Finset.sum_sub_distrib,Finset.sum_add_distrib,csum,rsum,lsum]

theorem determinantSplit_rankOneIntersection (ψ : AddChar k ℂ) (nt : ψ≠1) (A : Mat k 3)
    (u v : Vec k 3) (nu : u≠0) (nv : v≠0) :
    let H := vecMulVec u v
    let q : ℂ := Fintype.card k
    let a := q^6-q^5
    let b := q^7-q^6
    determinantSplitIntersection ψ H A=
      a^2*((if A *ᵥ u=0 then q^3 else 0)+(if Aᵀ *ᵥ v=0 then q^3 else 0)-
        (if (A*H).trace=0 then q else 0))+a*b*(1+ψ (-(A*H).trace)) := by
  intro H q a b
  let val (X : Mat k 3) := ψ ((A*X).trace)
  have hr : H.rank≤1 := rank_vecMulVec_le ..
  have nonzero : H≠0 := determinantField_tensorNeZero nu nv
  have minus : (-H).rank=H.rank := by
    have negLin : (-H).mulVecLin= -H.mulVecLin := by ext x; simp
    rw [←finrank_range_mulVecLin,negLin,LinearMap.range_neg,finrank_range_mulVecLin]
  have point (X : Mat k 3) :
      determinantSplitCorrection (X+H)*determinantSplitCorrection X*val X=
        a^2*(if X.rank≤1 ∧ (X+H).rank≤1 then val X else 0)+
        (if X=0 then a*b else 0)+(if X= -H then a*b*ψ (-(A*H).trace) else 0) := by
    simp only [determinantSplit_lowCorrection]
    change ((if (X+H).rank≤1 then a else 0)+(if X+H=0 then b else 0))*
      ((if X.rank≤1 then a else 0)+(if X=0 then b else 0))*val X=_
    by_cases xz : X=0
    · subst X
      simp [nonzero,hr,val]
      ring
    by_cases neg : X= -H
    · subst X
      simp [xz,minus,hr,val]
      ring
    have off : X+H≠0 := fun eq ↦ neg (eq_neg_of_add_eq_zero_left eq)
    simp only [off,neg,xz,ite_false,add_zero]
    by_cases lo : X.rank≤1 <;> by_cases hi : (X+H).rank≤1 <;>
      simp only [lo,hi,and_true,and_false,ite_true,ite_false,zero_mul,mul_zero]
    ring
  change (∑ X : Mat k 3,determinantSplitCorrection (X+H)*determinantSplitCorrection X*val X)=_
  simp_rw [point,Finset.sum_add_distrib,←Finset.mul_sum]
  simp only [val,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    show (∑ X : Mat k 3,if X.rank≤1 ∧ (X+H).rank≤1 then ψ ((A*X).trace) else 0)=_
      from determinantSplit_rankOneRulings ψ nt A u v nu nv,q]
  ring

end DimensionGrowth
