/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankShell
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence

/-! Exact spectral formula for the zero-frequency split correlation.
Squaring the single-factor transform and summing the trace character is
Fourier inversion for the original, centered singular indicator. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

def determinantSplitCentered (M : Mat k 3) : ℂ :=
  (if M.det=0 then 1 else 0)-(Fintype.card k:ℂ)⁻¹

def determinantSplitZero (H : Mat k 3) : ℂ :=
  ∑ X : Mat k 3,determinantSplitCentered (X+H)*determinantSplitCentered X

theorem determinantSplit_zeroSpectrum (ψ : AddChar k ℂ) (nt : ψ≠1) (H : Mat k 3) :
    (Fintype.card k:ℂ)^9*determinantSplitZero H=
      ∑ A : Mat k 3,determinantSplitSingle ψ A^2*ψ ((A*H).trace) := by
  let q : ℂ := Fintype.card k
  let g := determinantSplitCentered (k:=k)
  have even (X : Mat k 3) : g (-X)=g X := by simp [g,determinantSplitCentered,Matrix.det_neg]
  have expand (A : Mat k 3) :
      determinantSplitSingle ψ A^2*ψ ((A*H).trace)=
        ∑ X : Mat k 3,∑ Y : Mat k 3,(g X*g Y)*ψ ((A*(X+Y+H)).trace) := by
    change (∑ X : Mat k 3,g X*ψ ((A*X).trace))^2*_=_
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
    rw [mul_add,mul_add,trace_add,trace_add,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
    ring
  have unique (X : Mat k 3) :
      (∑ Y : Mat k 3,(g X*g Y)*(if X+Y+H=0 then q^9 else 0))=q^9*(g (X+H)*g X) := by
    rw [Finset.sum_eq_single (-(X+H))]
    · rw [ite_eq_left (by abel : X+ -(X+H)+H=0),even]
      ring
    · intro Y _ off
      have ne : X+Y+H≠0 := fun z ↦ off (by linear_combination (norm:=abel) z)
      rw [ite_eq_right ne,mul_zero]
    · simp
  symm
  simp_rw [expand]
  rw [Finset.sum_comm]
  change _=q^9*∑ X : Mat k 3,g (X+H)*g X
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,determinantSplit_traceOrthogonality ψ nt]
  exact unique X

omit [Fintype k] in
theorem determinantSplit_singularRank (X : Mat k 3) : X.det=0 ↔ X.rank<3 := by
  rw [←X.det_mulVecLin,LinearMap.det_eq_zero_iff_ker_ne_bot]
  have ker : X.mulVecLin.ker≠⊥ ↔ finrank k X.mulVecLin.ker≠0 :=
    (not_congr Submodule.finrank_eq_zero).symm
  rw [ker]
  have dim := X.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at dim
  omega

theorem determinantSplit_singularShell (ψ : AddChar k ℂ) (nt : ψ≠1) (H : Mat k 3) (nonzero : H≠0) :
    (∑ A : Mat k 3,if A.det=0 then ψ ((H*A).trace) else 0)=determinantSplitSingle ψ H := by
  have total : (∑ A : Mat k 3,ψ ((H*A).trace))=0 := by
    simpa only [trace_mul_comm H,nonzero,ite_false] using determinantSplit_traceOrthogonality ψ nt H
  unfold determinantSplitSingle
  simp_rw [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,total,mul_zero,sub_zero]
  exact Finset.sum_congr rfl fun A _ ↦ by split_ifs <;> simp

/-- Only the Fourier transforms of the two rank cones enter after
telescoping the three nonzero frequency ranks. -/
theorem determinantSplit_zeroConeFormula (ψ : AddChar k ℂ) (nt : ψ≠1) (H : Mat k 3) (nz : H≠0) :
    let q : ℂ := Fintype.card k
    let f₀ := q^7-q^5-q^4+q^3
    let f₁ := q^6-(q+1)*q^4+q^3
    let f₂ := q^3-q^4
    let f₃ := q^3
    q^9*determinantSplitZero H =
      (f₀^2-f₁^2)+(f₁^2-f₂^2)*((determinantContainingFlags H.mulVecLin.range 2:ℂ)*q^3-(q^2+q))+
      (f₂^2-f₃^2)*determinantSplitSingle ψ H := by
  intro q f₀ f₁ f₂ f₃
  let val (X : Mat k 3) := ψ ((H*X).trace)
  have rewrite (X : Mat k 3) : determinantSplitSingle ψ X^2*ψ ((X*H).trace)=
      (if X=0 then f₀^2-f₁^2 else 0)+(f₁^2-f₂^2)*(if X.rank≤1 then val X else 0)+
      (f₂^2-f₃^2)*(if X.det=0 then val X else 0)+f₃^2*val X := by
    rw [determinantSplit_singleByRank ψ nt,determinantSplit_singularRank,trace_mul_comm X H]
    by_cases z : X=0
    · subst X
      simp [f₀,f₁,f₂,f₃,q,val]
    simp only [z,ite_false]
    have cap := X.rank_le_width
    have pos : X.rank≠0 := by
      intro zero
      exact z ((determinantFrame_rankLtOne X).mp (by omega))
    interval_cases rk : X.rank
    · exact (pos rfl).elim
    all_goals norm_num [q,f₀,f₁,f₂,f₃,val]
    all_goals ring
  have all : (∑ X : Mat k 3,val X)=0 := by
    simpa only [val,trace_mul_comm H,nz,ite_false] using determinantSplit_traceOrthogonality ψ nt H
  rw [determinantSplit_zeroSpectrum ψ nt H]
  simp_rw [rewrite,Finset.sum_add_distrib,←Finset.mul_sum]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,all,mul_zero,add_zero,val,
    determinantSplit_lowRankShell ψ nt,determinantSplit_singularShell ψ nt H nz,q]

/-- Exact zero-frequency correlation at each nonzero split shift. -/
theorem determinantSplit_zeroByRank (ψ : AddChar k ℂ) (nt : ψ≠1) (H : Mat k 3) (nz : H≠0) :
    let q : ℂ := Fintype.card k
    determinantSplitZero H=if H.rank=1 then q^7-q^6-2*q^5+q^4+3*q^3-2*q^2
      else if H.rank=2 then q^6-2*q^5+3*q^3-2*q^2 else q^4-2*q^2 := by
  intro q
  have pos : H.rank≠0 := fun eq ↦ nz ((determinantFrame_rankLtOne H).mp (by omega))
  have qnz : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 9 qnz)
  rw [determinantSplit_zeroConeFormula ψ nt H nz,determinantContainingFlags_planes,
    finrank_range_mulVecLin,determinantSplit_singleByRank ψ nt]
  have cap := H.rank_le_width
  interval_cases rk : H.rank
  · exact (pos rfl).elim
  all_goals norm_num [Finset.sum_range_succ,q]
  all_goals ring

/-- Change of variables from an arbitrary split presentation to the matrix
correlation, at the zero trace frequency. -/
theorem matrixPresentation_splitZero {E : Type} [Field E] [Fintype E] [Algebra k E]
    (degree : finrank k E=1) (F : Poly k 9) (U : Vec k 9 →ₗ[k] Mat E 3)
    (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (h l : Vec k 9)
    (trace : ∀ x,dot l x=0) :
    correlationFT ψ (centered F Set.univ) h l=determinantSplitZero (U h) := by
  have image : Set.range U=Set.univ := by
    simpa only [degree,show ¬(1:ℕ)=2 by decide,false_implies,zero_mul,trace_zero,true_and,
      Set.ofPred_true] using pres.2.1
  let e := Equiv.ofBijective U ⟨pres.1,Set.range_eq_univ.mp image⟩
  obtain ⟨c,nonzero,evaluate⟩ := pres.2.2.2
  have size : Fintype.card E=Fintype.card k := by
    rw [Module.card_eq_pow_finrank (K:=k) (V:=E),degree,pow_one]
  have hit (x : Vec k 9) : MvPolynomial.eval x F=0 ↔ (U x).det=0 := by
    rw [←(algebraMap k E).injective.eq_iff,map_zero,evaluate x,mul_eq_zero]
    exact or_iff_right nonzero
  unfold correlationFT singleFT determinantSplitZero
  rw [←Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro x _
  change _=determinantSplitCentered (U x+U h)*determinantSplitCentered (U x)
  simp only [centered,Set.mem_univ,ite_true,hit,map_add,trace,AddChar.map_zero_eq_one,mul_one,
    determinantSplitCentered,size]

end DimensionGrowth
