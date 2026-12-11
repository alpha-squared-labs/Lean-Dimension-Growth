/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankTwoMixed
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOnePencils
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantSectionRankOne
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence

/-! A rank-one pencil through a rank-two matrix contains at most
one matrix of rank at most one. Through a rank-one matrix its low
members are governed by the two rulings of the Segre cone. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

def determinantSplitPencilFlags (A J : Mat k 3) : ℕ :=
  ∑ s : k,if s=0 then 0 else determinantContainingFlags (A+s • J).mulVecLin.range 2

omit [Fintype k] in
theorem determinantSplit_adjugatePencil (A J : Mat k 3) (low : J.rank≤1) (s : k) :
    (A+s • J).adjugate=A.adjugate+s • ((A+J).adjugate-A.adjugate) := by
  obtain ⟨_,u,v,_,rfl⟩ := determinantRankOne_normalized J low
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_three,vecMulVec] <;> ring

theorem determinantPencil_lowUnique (A J : Mat k 3) (ar : A.rank=2) (jr : J.rank≤1) :
    (Finset.univ.filter (fun s : k ↦ (A+s • J).rank≤1)).card≤1 := by
  let D := (A+J).adjugate-A.adjugate
  have z (s : k) (lo : (A+s • J).rank≤1) : A.adjugate+s • D=0 := by
    rw [show A.adjugate+s • D=(A+s • J).adjugate from (determinantSplit_adjugatePencil A J jr s).symm]
    exact (determinantField_adjugateZero _).mpr lo
  apply Finset.card_le_one.mpr
  intro s hs t ht
  have eq := z s (Finset.mem_filter.mp hs).2
  have ne : D≠0 := fun zero ↦ by
    rw [zero,smul_zero,add_zero] at eq
    have := (determinantField_adjugateZero A).mp eq
    omega
  exact (smul_left_injective k ne) (add_left_cancel (eq.trans (z t (Finset.mem_filter.mp ht).2).symm))

omit [Fintype k] in
theorem determinantPencil_rankLower (A J : Mat k 3) (jr : J.rank≤1) (s : k) :
    A.rank≤(A+s • J).rank+1 := by
  have minus : ((-s) • J).rank≤1 := by
    by_cases zero : s=0
    · simp [zero]
    · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr zero))]
      exact jr
  have b := determinantSplit_rankAdd (A+s • J) ((-s) • J)
  rw [neg_smul,add_neg_cancel_right] at b
  rw [neg_smul] at minus
  omega

private theorem planeWeights (X : Mat k 3) :
    determinantContainingFlags X.mulVecLin.range 2=
      if X.rank=0 then (Fintype.card k)^2+Fintype.card k+1 else if X.rank=1 then Fintype.card k+1
      else if X.rank=2 then 1 else 0 := by
  rw [determinantContainingFlags_planes,finrank_range_mulVecLin]
  have cap := X.rank_le_width
  interval_cases rk : X.rank <;> simp [Finset.sum_range_succ] <;> omega

omit [Field k] in
private theorem sum_bonus (P : k → Prop) [DecidablePred P] (n : ℕ) :
    (∑ s : k, if P s then n else 0)=(Finset.univ.filter P).card*n := by
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]

theorem determinantSplit_pencilThroughUnit (A J : Mat k 3) (unit : IsUnit A.det) (jr : J.rank≤1) :
    determinantSplitPencilFlags A J≤1 := by
  have ar : A.rank=3 := by
    have := mt (determinantSplit_singularRank A).mpr unit.ne_zero
    have := A.rank_le_width; omega
  have low (s : k) : (s • J).rank≤1 := by
    by_cases zero : s=0
    · simp [zero]
    · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero zero)]
      exact jr
  let c := (A.adjugate*J).trace
  have eq (s : k) : (A+s • J).det=A.det+s*c := by
    rw [add_comm,determinantSplit_rankOneUpdate A _ (low s),Matrix.mul_smul,trace_smul,smul_eq_mul]
  let zeros (s : k) := (A+s • J).det=0
  have rare : (Finset.univ.filter zeros).card≤1 := by
    apply Finset.card_le_one.mpr
    intro s hs t ht
    have st := (eq s).symm.trans (Finset.mem_filter.mp hs).2
    have tt := (eq t).symm.trans (Finset.mem_filter.mp ht).2
    have nz : c≠0 := fun zero ↦ unit.ne_zero (by simpa only [zero,mul_zero,add_zero] using st)
    exact mul_right_cancel₀ nz (add_left_cancel (st.trans tt.symm))
  calc
    determinantSplitPencilFlags A J ≤ ∑ s : k,if zeros s then 1 else 0 := by
      apply Finset.sum_le_sum
      intro s _
      have rank := determinantPencil_rankLower A J jr s
      change (if s=0 then 0 else determinantContainingFlags (A+s • J).mulVecLin.range 2)≤
        if (A+s • J).det=0 then 1 else 0
      simp only [planeWeights,determinantSplit_singularRank]
      split_ifs <;> omega
    _ ≤ 1 := by rw [sum_bonus,mul_one]; exact rare

theorem determinantSplit_pencilThroughRankTwo (A J : Mat k 3) (ar : A.rank=2) (jr : J.rank≤1) :
    determinantSplitPencilFlags A J≤2*Fintype.card k := by
  let lo (s : k) := (A+s • J).rank≤1
  calc
    _ ≤ ∑ s : k,(1+(if lo s then Fintype.card k else 0)) := by
      apply Finset.sum_le_sum
      intro s _
      have low := determinantPencil_rankLower A J jr s
      simp only [planeWeights,lo]
      split_ifs <;> omega
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,sum_bonus]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
      have rare : (Finset.univ.filter lo).card≤1 := determinantPencil_lowUnique A J ar jr
      nlinarith [Nat.mul_le_mul_right (Fintype.card k) rare]

theorem determinantSplit_pencilThroughRankOne (A J : Mat k 3) (jr : J.rank=1) :
    determinantSplitPencilFlags A J≤3*(Fintype.card k)^2 := by
  let q := Fintype.card k
  let z (s : k) := A+s • J=0
  have nz : J≠0 := fun fall ↦ by simp [fall] at jr
  have rare : (Finset.univ.filter z).card≤1 := by
    apply Finset.card_le_one.mpr
    intro s hs t ht
    exact (smul_left_injective k nz) (add_left_cancel (((Finset.mem_filter.mp hs).2 : A+s • J=0).trans
      ((Finset.mem_filter.mp ht).2 : A+t • J=0).symm))
  calc
    _ ≤ ∑ s : k,((q+1)+(if z s then q^2 else 0)) := by
      apply Finset.sum_le_sum
      intro s _
      have zero : A+s • J=0 ↔ (A+s • J).rank=0 := by rw [←determinantFrame_rankLtOne]; omega
      simp only [planeWeights,z,zero,q]
      split_ifs <;> omega
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,sum_bonus]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have one : 1≤q := Fintype.card_pos
      change q*(q+1)+(Finset.univ.filter z).card*q^2≤3*q^2
      nlinarith [Nat.mul_le_mul_right (q^2) rare,Nat.mul_le_mul_left q one]

omit [Fintype k] in
theorem determinantPencil_transverseRank (T A : Mat k 3) (rt : T.rank=2) (ra : A.rank=1)
    (left : T*A≠0) (right : A*T≠0) (s : k) (nz : s≠0) : ¬(A+s • T.adjugate).rank≤1 := by
  have adj := determinantSplit_adjugateRankTwo T rt
  obtain ⟨j,u,v,nj,repr⟩ := determinantRankOne_normalized T.adjugate adj.le
  have nu : u≠0 := fun eq ↦ by simp [eq] at nj
  have nv : v≠0 := fun eq ↦ by simp [repr,eq] at adj
  have zero : T.det=0 := (determinantSplit_singularRank _).mpr (by omega)
  have ku : T *ᵥ u=0 := by
    have eq := T.mul_adjugate
    rw [zero,zero_smul,repr,mul_vecMulVec,vecMulVec_eq_zero] at eq
    exact eq.resolve_right nv
  have kv : v ᵥ* T=0 := by
    have eq := T.adjugate_mul
    rw [zero,zero_smul,repr,vecMulVec_mul,vecMulVec_eq_zero] at eq
    exact eq.resolve_left nu
  intro lo
  rw [repr,←vecMulVec_smul] at lo
  rcases determinantRankOne_pencil A u (s • v) nu (smul_ne_zero nz nv) ra.le lo with ⟨y,ey⟩|⟨x,ex⟩
  · exact left (by rw [ey,mul_vecMulVec,ku,zero_vecMulVec])
  · exact right (by rw [ex,vecMulVec_mul,smul_vecMul,kv,smul_zero,vecMulVec_zero])

theorem determinantSplit_pencilTransverse (T A : Mat k 3) (rt : T.rank=2) (ra : A.rank=1)
    (left : T*A≠0) (right : A*T≠0) :
    determinantSplitPencilFlags A T.adjugate≤Fintype.card k := by
  have trans := determinantPencil_transverseRank T A rt ra left right
  calc
    _ ≤ ∑ _ : k,1 := by
      apply Finset.sum_le_sum
      intro s _
      by_cases nz : s=0
      · simp [nz]
      have high := trans s nz
      simp only [nz,ite_false,planeWeights]
      split_ifs <;> omega
    _ = _ := by simp

end DimensionGrowth
