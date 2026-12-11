/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankTwoErrors

/-! The two reciprocal equations for a rank-two argument. An additional
application of one equation keeps the stronger orientation when a
one-sided vanishing or a scalar compression makes their errors unequal. -/

public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

private theorem reciprocalPair (ψ : AddChar k ℂ) (H A : Mat k 3) (c : ℝ) (nc : 0≤c) (n : ℕ)
    (f : ‖determinantSplitError ψ H A‖≤c*(Fintype.card k:ℝ)^(9+n))
    (s : ‖determinantSplitError ψ A H‖≤c*(Fintype.card k:ℝ)^(9+n)) :
    ‖determinantSplitPair ψ H A‖≤(2*c)*(Fintype.card k:ℝ)^n ∧
    ‖determinantSplitPair ψ A H‖≤(2*c)*(Fintype.card k:ℝ)^n := by
  let q : ℝ := Fintype.card k
  have eq : c*q^(9+n)=q^9*(c*q^n) := by rw [pow_add]; ring
  have a := determinantSplit_mutualBound ψ H A (c*q^n) (by dsimp [q]; positivity) (f.trans_eq eq) (s.trans_eq eq)
  simpa only [mul_assoc,q] using a

theorem determinantSplit_twoPairBound (ψ : AddChar k ℂ) (nt : ψ≠1) (H A : Mat k 3)
    (hr : H.rank=2) (ar : A.rank=2) :
    let q : ℝ := Fintype.card k
    ‖determinantSplitPair ψ H A‖≤18*q^
      (if (∃ c : k,H*A*H=c • H) ∨ (∃ c : k,A*H*A=c • A) then 5 else 4 : ℕ) := by
  intro q
  have oq : 1≤q := by dsimp only [q]; exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  have f := determinantSplit_rankTwoError ψ nt A H ar (Or.inl hr)
  have s := determinantSplit_rankTwoError ψ nt H A hr (Or.inl ar)
  dsimp only at f s
  by_cases ex : (∃ c : k,H*A*H=c • H) ∨ (∃ c : k,A*H*A=c • A)
  · rw [ite_eq_left ex]
    have grow := pow_le_pow_right₀ oq (show 13≤14 by decide)
    have first : ‖determinantSplitError ψ H A‖≤9*q^14 := by split_ifs at f <;> linarith
    have second : ‖determinantSplitError ψ A H‖≤9*q^14 := by split_ifs at s <;> linarith
    simpa only [q,show (2:ℝ)*9=18 by norm_num] using (reciprocalPair ψ H A 9 (by norm_num) 5 first second).1
  · rw [ite_eq_right ex]
    rw [ite_eq_right (mt Or.inr ex)] at f
    rw [ite_eq_right (mt Or.inl ex)] at s
    simpa only [q,show (2:ℝ)*9=18 by norm_num] using (reciprocalPair ψ H A 9 (by norm_num) 4 f s).1

theorem determinantSplit_oneTwoPairBounds (ψ : AddChar k ℂ) (nt : ψ≠1) (T A : Mat k 3) (rt : T.rank=2) (ra : A.rank=1) :
    let q : ℝ := Fintype.card k
    ‖determinantSplitPair ψ A T‖≤33*q^(if T*A=0 ∨ A*T=0 then 5 else 4 : ℕ) ∧
    ‖determinantSplitPair ψ T A‖≤22*q^(if T*A=0 ∨ A*T=0 then 6 else 4 : ℕ) := by
  intro q
  have oq : 1≤q := by dsimp only [q]; exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  have f := determinantSplit_rankTwoLowError ψ nt T A rt ra
  have s := determinantSplit_lowRankTwoError ψ nt T A rt ra
  dsimp only at f s
  by_cases z : T*A=0 ∨ A*T=0
  · simp only [z,ite_true] at f s ⊢
    have grow : 11*q^14≤11*q^15 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ oq (show 14≤15 by decide)) (by norm_num)
    have b := reciprocalPair ψ A T 11 (by norm_num) 6 (f.trans grow) (s.trans (by gcongr; norm_num))
    have swap : ‖determinantSplitPair ψ T A‖≤q*(22*q^5) := b.2.trans_eq (by dsimp [q]; ring)
    have error : ‖determinantSplitError ψ A T‖≤q^9*(11*q^5) := f.trans_eq (by dsimp [q]; ring)
    have small := determinantSplit_transferBound ψ A T _ _ swap error
    exact ⟨small.trans_eq (by ring),by simpa only [q,show (2:ℝ)*11=22 by norm_num] using b.2⟩
  · simp only [z,ite_false] at f s ⊢
    have b := reciprocalPair ψ A T 11 (by norm_num) 4 f (s.trans (by gcongr; norm_num))
    exact ⟨b.1.trans (by gcongr; norm_num),by simpa only [q,show (2:ℝ)*11=22 by norm_num] using b.2⟩

theorem determinantSplit_unitTwoPairBounds (ψ : AddChar k ℂ) (nt : ψ≠1) (T : Mat k 3) (rt : T.rank=2) :
    let q : ℝ := Fintype.card k
    ‖determinantSplitPair ψ 1 T‖≤36*q^(if ∃ c : k,T^2=c • T then 5 else 4 : ℕ) ∧
    ‖determinantSplitPair ψ T 1‖≤54*q^4 := by
  intro q
  have oq : 1≤q := by dsimp only [q]; exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  have f := determinantSplit_rankTwoError ψ nt T 1 rt (Or.inr (by simp))
  dsimp only at f
  simp only [mul_one,←pow_two] at f
  have ns := determinantSplit_singularNonscalar T (by omega) (by omega)
  have zero : determinantSplitIntersection ψ (1:Mat k 3) T=0 := by simp [determinantSplitIntersection,determinantSplit_correctionsDisjoint]
  have second := determinantSplit_errorBound ψ nt T 1 _ 0 (determinantSplit_mixedIdentityNonscalar ψ nt T ns)
    (determinantSplit_mixedIdentityNonscalar ψ⁻¹ (inv_ne_one.mpr nt) T ns) (by rw [zero,norm_zero])
  have s : ‖determinantSplitError ψ T 1‖≤18*q^13 := second.trans_eq (by dsimp only [q]; ring)
  by_cases ex : ∃ c : k,T^2=c • T
  · rw [ite_eq_left ex] at f ⊢
    have grow : 18*q^13≤18*q^14 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ oq (show 13≤14 by decide)) (by norm_num)
    have coarse := (reciprocalPair ψ 1 T 18 (by norm_num) 5 (f.trans (by gcongr; norm_num))
      (s.trans grow)).1
    have swap : ‖determinantSplitPair ψ 1 T‖≤q*(36*q^4) := coarse.trans_eq (by dsimp [q]; ring)
    have error : ‖determinantSplitError ψ T 1‖≤q^9*(18*q^4) := s.trans_eq (by ring)
    exact ⟨by simpa only [q,show (2:ℝ)*18=36 by norm_num] using coarse,
      (determinantSplit_transferBound ψ T 1 _ _ swap error).trans_eq (by ring)⟩
  · rw [ite_eq_right ex] at f ⊢
    have b := reciprocalPair ψ 1 T 18 (by norm_num) 4 (f.trans (by gcongr; norm_num)) s
    exact ⟨by simpa only [q,show (2:ℝ)*18=36 by norm_num] using b.1,b.2.trans (by gcongr; norm_num)⟩

end DimensionGrowth
