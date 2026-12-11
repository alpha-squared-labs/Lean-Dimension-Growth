/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantBinaryTraceSlice
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankTwoFrame

/-! The intersection term for every rank-two shift is exactly the
binary trace slice of its compressed frequency. This gives one
additional power of cancellation whenever the compression is nonscalar. -/

public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

omit [Fintype k] in
theorem determinantBinary_lowRank (Y : Mat k 2) : Y.det=0 ↔ Y.rank≤1 := by
  rw [←Y.det_mulVecLin,LinearMap.det_eq_zero_iff_ker_ne_bot]
  have ker : Y.mulVecLin.ker≠⊥ ↔ finrank k Y.mulVecLin.ker≠0 := (not_congr Submodule.finrank_eq_zero).symm
  rw [ker]
  have dim := Y.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at dim
  omega

omit [Fintype k] in
theorem determinantBinary_shiftPair (Y : Mat k 2) :
    Y.rank≤1 ∧ (Y+1).rank≤1 ↔ Y.det=0 ∧ Y.trace= -1 := by
  have det : (Y+1).det=Y.det+Y.trace+1 := by
    simp [det_fin_two,trace_fin_two]
    ring
  rw [←determinantBinary_lowRank,←determinantBinary_lowRank,det]
  constructor
  · rintro ⟨z,s⟩
    refine ⟨z,?_⟩; rw [z,zero_add] at s
    exact eq_neg_of_add_eq_zero_left s
  · rintro ⟨z,s⟩
    simp [z,s]

theorem determinantSplit_rankTwoIntersection (ψ : AddChar k ℂ) (T A : Mat k 3) (rt : T.rank=2)
    (f : DeterminantRankTwoFactorization T) :
    let q : ℂ := Fintype.card k
    determinantSplitIntersection ψ T A=(q^6-q^5)^2*determinantBinaryTraceSlice ψ (f.right*A*f.left) := by
  intro q
  let a := q^6-q^5
  let val (X : Mat k 3) := ψ ((A*X).trace)
  let V := {X : Mat k 3 // X.rank≤1 ∧ (X+T).rank≤1}
  let W := {Y : Mat k 2 // Y.det=0 ∧ Y.trace= -1}
  have hit (Y : Mat k 2) : (f.lift Y).rank≤1 ∧ (f.lift Y+T).rank≤1 ↔ Y.det=0 ∧ Y.trace= -1 := by
    rw [←f.lift_shift,f.lift_rank,f.lift_rank,determinantBinary_shiftPair]
  let e : W ≃ V := Equiv.ofBijective (fun Y ↦ ⟨f.lift Y.1,(hit Y.1).mpr Y.2⟩) (by
    constructor
    · intro x y eq
      exact Subtype.ext ((Function.LeftInverse.injective f.project_lift) (congrArg Subtype.val eq))
    · intro x
      have recover := f.lift_project_on_pair rt x.1 x.2.1 x.2.2
      exact ⟨⟨f.project x.1,(hit _).mp (recover.symm ▸ x.2)⟩,Subtype.ext recover⟩)
  have nz : T≠0 := fun z ↦ by simp [z] at rt
  have null : determinantSplitCorrection T=0 := by simp [determinantSplitCorrection,nz,rt]
  have point (X : Mat k 3) : determinantSplitCorrection (X+T)*determinantSplitCorrection X*val X=
      a^2*(if X.rank≤1 ∧ (X+T).rank≤1 then val X else 0) := by
    by_cases xz : X=0
    · simp [xz,null,rt]
    by_cases zero : X+T=0
    · have eq : X= -T := eq_neg_of_add_eq_zero_left zero
      have low : ¬X.rank≤1 := by
        have lin : (-T).mulVecLin= -T.mulVecLin := by ext v; simp
        rw [eq,←finrank_range_mulVecLin,lin,LinearMap.range_neg,finrank_range_mulVecLin,rt]
        decide
      simp [eq,determinantSplit_correction_neg,null,show ¬(-T).rank≤1 from eq ▸ low]
    simp only [determinantSplit_lowCorrection,zero,xz,ite_false,add_zero]
    change (if (X+T).rank≤1 then a else 0)*(if X.rank≤1 then a else 0)*val X=_
    by_cases lo : X.rank≤1 <;> by_cases hi : (X+T).rank≤1 <;>
      simp only [lo,hi,and_true,and_false,ite_true,ite_false,zero_mul,mul_zero]
    ring
  have tr : (∑ X : V,val X.val)=determinantBinaryTraceSlice ψ (f.right*A*f.left) := by
    rw [←Equiv.sum_comp e,determinantBinaryTraceSlice,←Finset.sum_filter]
    rw [Finset.sum_subtype _ (p:=fun Y : Mat k 2 ↦ Y.det=0 ∧ Y.trace= -1) (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    change ψ ((A*f.lift Y.val).trace)=_
    rw [f.trace_lift]
  change (∑ X : Mat k 3,determinantSplitCorrection (X+T)*determinantSplitCorrection X*val X)=_
  simp_rw [point,←Finset.mul_sum]
  rw [←Finset.sum_filter,Finset.sum_subtype _ (p:=fun X : Mat k 3 ↦ X.rank≤1 ∧ (X+T).rank≤1)
    (fun _ ↦ by simp),tr]

theorem determinantSplit_rankTwoIntersectionNorm (ψ : AddChar k ℂ) (nt : ψ≠1) (T A : Mat k 3) (rt : T.rank=2) :
    ‖determinantSplitIntersection ψ T A‖≤3*(Fintype.card k:ℝ)^(if ∃ c : k,T*A*T=c • T then 14 else 13 : ℕ) := by
  obtain ⟨f⟩ := determinantSplit_rankTwoFactor T rt
  let q : ℝ := Fintype.card k
  let Q : ℂ := Fintype.card k
  have normQ : ‖Q‖=q := Complex.norm_natCast _
  have coeff : ‖Q^6-Q^5‖≤q^6 := by
    rw [show Q^6-Q^5=Q^5*(Q-1) by ring,norm_mul,norm_pow,normQ]
    calc
      _ ≤ q^5*q := mul_le_mul_of_nonneg_left (determinantSplit_cardSubOne k) (by dsimp only [q]; positivity)
      _ = _ := by ring
  have b := determinantBinary_traceBound ψ nt (f.right*A*f.left)
  simp only [f.compression_scalar] at b
  rw [determinantSplit_rankTwoIntersection ψ T A rt f,norm_mul,norm_pow]
  calc
    _ ≤ (q^6)^2*(3*q^(if ∃ c : k,T*A*T=c • T then 2 else 1 : ℕ)) := by gcongr
    _ = _ := by dsimp only [q]; split_ifs <;> ring

end DimensionGrowth
