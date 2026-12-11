/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianRankTwoFrame
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankTwoPencils
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankTwoMixed
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitZeroSpectrum
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence

/-! Rank weights on a cofactor pencil through a Hermitian frequency.
All sums range over the original field; the rank-one perturbation and
its unique low-rank parameter are checked over the coefficient field. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

def hermitianPencilSum (k : Type) [Field k] [Fintype k] {E : Type} [Field E] [Algebra k E]
    (A J : Mat E 3) : ℂ := ∑ s : k,if s=0 then 0 else hermitianLowWeight k (A+algebraMap k E s • J)

omit [Algebra k E] [Fintype E] in
theorem hermitianLowWeight_minRank (A : Mat E 3) (e : ℕ) (high : 2≤A.rank+e) :
    ‖hermitianLowWeight k A‖≤(Fintype.card k:ℝ)^e := by
  apply (hermitianLowWeight_rankBound (k:=k) A).trans
  apply pow_le_pow_right₀ (by exact_mod_cast (Fintype.card_pos (α:=k)))
  split_ifs <;> omega

private theorem sparseSum (w : k → ℂ) (e : ℕ) (S : Finset k) (rare : S.card≤1)
    (small : ∀ s : k,s∉S → ‖w s‖≤(Fintype.card k:ℝ)^e)
    (large : ∀ s : k,‖w s‖≤(Fintype.card k:ℝ)^(1+e)) :
    ‖∑ s : k,w s‖≤2*(Fintype.card k:ℝ)^(1+e) := by
  let q : ℝ := Fintype.card k
  have sc : (S.card:ℝ)≤1 := by exact_mod_cast rare
  calc
    _ ≤ ∑ s : k,‖w s‖ := norm_sum_le ..
    _ ≤ ∑ s : k,(q^e+(if s∈S then q^(1+e) else 0)) := Finset.sum_le_sum fun s _ ↦ by
      by_cases mem : s∈S
      · rw [ite_eq_left mem]; exact (large s).trans (le_add_of_nonneg_left (by dsimp [q]; positivity))
      · simpa only [mem,ite_false,add_zero] using small s mem
    _ = q*q^e+(S.card:ℝ)*q^(1+e) := by simp [Finset.sum_add_distrib,q]
    _ ≤ 2*q^(1+e) := by
      rw [pow_add,pow_one]
      nlinarith [mul_le_mul_of_nonneg_right sc (mul_nonneg (by dsimp [q]; positivity) (by dsimp [q]; positivity) : 0≤q*q^e)]

omit [Fintype E] in
theorem hermitianPencilSum_general (A J : Mat E 3) (jr : J.rank=1) :
    ‖hermitianPencilSum k A J‖≤2*(Fintype.card k:ℝ)^2 := by
  let P (s : k) := A+algebraMap k E s • J
  let S := Finset.univ.filter (fun s : k ↦ P s=0)
  have jn : J≠0 := fun eq ↦ by simp [eq] at jr
  have rare : S.card≤1 := Finset.card_le_one.mpr fun s hs t ht ↦
    (algebraMap k E).injective ((smul_left_injective E jn) (add_left_cancel
      (((Finset.mem_filter.mp hs).2 : P s=0).trans ((Finset.mem_filter.mp ht).2 : P t=0).symm)))
  apply sparseSum (fun s : k ↦ if s=0 then 0 else hermitianLowWeight k (P s)) 1 S rare
  · intro s off
    by_cases z : s=0
    · simp [z]
    rw [ite_eq_right z]
    have pos : 1≤(P s).rank := Nat.le_of_not_gt (fun lt ↦ off (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(determinantFrame_rankLtOne _).mp lt⟩))
    exact hermitianLowWeight_minRank _ _ (by omega)
  · intro s
    by_cases z : s=0
    · simp [z]
    rw [ite_eq_right z]; exact hermitianLowWeight_bound _

theorem hermitianPencilSum_regular (T A : Mat E 3) (rt : T.rank=2)
    (regular : 2≤A.rank ∨ (A.rank=1 ∧ T*A≠0 ∧ A*T≠0)) :
    ‖hermitianPencilSum k A T.adjugate‖≤2*(Fintype.card k:ℝ) := by
  let J := T.adjugate
  let P (s : k) := A+algebraMap k E s • J
  let S := Finset.univ.filter (fun s : k ↦ s≠0 ∧ (P s).rank≤1)
  have jr : J.rank=1 := determinantSplit_adjugateRankTwo T rt
  have nonzero (s : k) (nz : s≠0) : 1≤(P s).rank := by
    rcases regular with hi|⟨lo,l,r⟩
    · have h := determinantPencil_rankLower A J jr.le (algebraMap k E s)
      change A.rank≤(P s).rank+1 at h
      omega
    · have h := determinantPencil_transverseRank T A rt lo l r (algebraMap k E s) ((map_ne_zero _).mpr nz)
      change ¬(P s).rank≤1 at h
      omega
  have rare : S.card≤1 := by
    by_cases two : A.rank=2
    · apply le_trans _ (determinantPencil_lowUnique A J two jr.le)
      exact Finset.card_le_card_of_injOn (algebraMap k E) (fun s mem ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(Finset.mem_filter.mp mem).2.2⟩) (algebraMap k E).injective.injOn
    have empty : S=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun s mem ↦ by
      obtain ⟨ns,low⟩ := (Finset.mem_filter.mp mem).2
      rcases regular with hi|⟨one,l,r⟩
      · have high := determinantPencil_rankLower A J jr.le (algebraMap k E s)
        change A.rank≤(P s).rank+1 at high
        omega
      · exact (determinantPencil_transverseRank T A rt one l r _ ((map_ne_zero _).mpr ns)) low
    simp [empty]
  have upper := sparseSum (fun s : k ↦ if s=0 then (0:ℂ) else hermitianLowWeight k (P s)) 0 S rare
  apply le_trans _ (by simp : 2*(Fintype.card k:ℝ)^(1+0)≤2*(Fintype.card k:ℝ))
  apply upper
  · intro s off
    by_cases zero : s=0
    · simp [zero]
    rw [ite_eq_right zero]
    have high : ¬(P s).rank≤1 := fun low ↦ off (Finset.mem_filter.mpr ⟨Finset.mem_univ _,zero,low⟩)
    exact hermitianLowWeight_minRank _ _ (by omega)
  · intro s
    by_cases zero : s=0
    · simp [zero]
    rw [ite_eq_right zero]
    exact hermitianLowWeight_minRank _ _ (by have := nonzero s zero; omega)

theorem hermitianFrame_mixedRankTwoNorm [NeZero (2:E)] (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (t a : Vec k 9) (rt : (U t).rank=2) (e : ℕ)
    (sum : ‖hermitianPencilSum k (U a) (U t).adjugate‖≤2*(Fintype.card k:ℝ)^(1+e)) :
    ‖hermitianFrameMixed ψ F U t a‖≤3*(Fintype.card k:ℝ)^(9+e) := by
  obtain ⟨d,n,hd,hn,test⟩ := hermitianFrame_cofactor deg F U pres t
  have zero : d=0 := (algebraMap k E).injective (by rw [hd,map_zero]; exact (determinantSplit_singularRank _).mpr (by omega))
  subst d
  let q : ℝ := Fintype.card k
  let Q : ℂ := Fintype.card k
  let S := hermitianPencilSum k (U a) (U t).adjugate
  have oq : 1≤q := by dsimp only [q]; exact_mod_cast (Fintype.card_pos (α:=k))
  have normQ : ‖Q‖=q := Complex.norm_natCast _
  have comp (s : k) : U (a+s • n)=U a+algebraMap k E s • (U t).adjugate := by
    rw [map_add,map_smul,hn]
    congr 1
    ext i j; exact Algebra.smul_def ..
  rw [hermitianFrame_mixedPencil deg F U pres ψ nt t a 0 n test]
  simp only [mul_zero,AddChar.map_zero_eq_one,one_mul,comp,ite_true]
  change ‖(Q^6-Q^5)*Q*(Q*S-(Q-1))‖≤3*q^(9+e)
  have coef : ‖Q^6-Q^5‖≤q^6 := by
    rw [show Q^6-Q^5=Q^5*(Q-1) by ring,norm_mul,norm_pow,normQ]
    calc
      _ ≤ q^5*q := mul_le_mul_of_nonneg_left (determinantSplit_cardSubOne k) (pow_nonneg (zero_le_one.trans oq) 5)
      _ = _ := by ring
  have last : ‖Q*S-(Q-1)‖≤q*(2*q^(1+e))+q := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,normQ]
    exact add_le_add (mul_le_mul_of_nonneg_left sum (zero_le_one.trans oq)) (determinantSplit_cardSubOne k)
  simp only [norm_mul,normQ]
  calc
    _ ≤ q^6*q*(q*(2*q^(1+e))+q) := by gcongr
    _ ≤ 3*q^(9+e) := by
      rw [pow_add,pow_add,pow_one]
      nlinarith [pow_le_pow_right₀ oq (show 8≤9 by decide),
        mul_le_mul_of_nonneg_left (one_le_pow₀ oq (n:=e)) (pow_nonneg (zero_le_one.trans oq) 9)]

end DimensionGrowth
