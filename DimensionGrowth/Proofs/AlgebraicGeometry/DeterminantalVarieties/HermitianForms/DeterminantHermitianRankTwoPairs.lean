/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianRankTwoPencils
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankTwoErrors
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitZeroSpectrum
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankTwoMixed
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankOnePairs
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitPairErrors
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence

/-! Reciprocal absolute estimates with a rank-two Hermitian argument.
When only the frequency is invertible, the original correlation gains
one power from the stronger of the two oriented inequalities. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

def hermitianFrameError (ψ : AddChar k ℂ) (F : Poly k 9) (U : Vec k 9 →ₗ[k] Mat E 3)
    (h a : Vec k 9) : ℂ :=
  let S := determinantPairedCorrelation ψ (hermitianFramePair U) (centered F Set.univ)
  let q : ℂ := Fintype.card k
  q^9*S h a-q^8*S a h

theorem hermitianFrame_rankTwoError [NeZero (2:E)] (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (t a : Vec k 9) (rt : (U t).rank=2) (an : U a≠0) :
    ‖hermitianFrameError ψ F U a t‖≤8*(Fintype.card k:ℝ)^
      (if ((U a).rank=1 ∧ (U t*U a=0 ∨ U a*U t=0)) ∨ (∃ c : E,U t*U a*U t=c • U t) then 14 else 13 : ℕ) := by
  let q : ℝ := Fintype.card k
  let scalar := ∃ c : E,U t*U a*U t=c • U t
  let bad := (U a).rank=1 ∧ (U t*U a=0 ∨ U a*U t=0)
  have one : 1≤q := by dsimp [q]; exact_mod_cast (Fintype.card_pos (α:=k))
  have grow := pow_le_pow_right₀ one (show 13≤14 by decide)
  have joint := hermitianFrame_rankTwoIntersectionNorm deg F U pres ψ nt t a rt
  change ‖hermitianFrameIntersection ψ U t a‖≤2*q^(if scalar then 14 else 13 : ℕ) at joint
  change ‖hermitianFrameError ψ F U a t‖≤8*q^(if bad ∨ scalar then 14 else 13 : ℕ)
  by_cases b : bad
  · rw [ite_eq_left (Or.inl b)]
    have mix (χ : AddChar k ℂ) (nz : χ≠1) : ‖hermitianFrameMixed χ F U t a‖≤3*q^10 :=
      hermitianFrame_mixedRankTwoNorm deg F U pres χ nz t a rt 1 (hermitianPencilSum_general _ _ (determinantSplit_adjugateRankTwo _ rt))
    have js : ‖hermitianFrameIntersection ψ U t a‖≤2*q^14 := by split_ifs at joint <;> linarith
    apply (hermitianFrame_errorNorm deg F U pres ψ nt a t (3*q^10) (2*q^14) mix js).trans_eq
    change 2*q^4*(3*q^10)+2*q^14=8*q^14
    ring
  · have pos : 1≤(U a).rank := Nat.le_of_not_gt (fun lt ↦ an ((determinantFrame_rankLtOne _).mp lt))
    have regular : 2≤(U a).rank ∨ ((U a).rank=1 ∧ U t*U a≠0 ∧ U a*U t≠0) := by
      by_cases r : (U a).rank=1
      · exact Or.inr ⟨r,fun z ↦ b ⟨r,Or.inl z⟩,fun z ↦ b ⟨r,Or.inr z⟩⟩
      · exact Or.inl (by omega)
    have mix (χ : AddChar k ℂ) (nz : χ≠1) : ‖hermitianFrameMixed χ F U t a‖≤3*q^9 :=
      hermitianFrame_mixedRankTwoNorm deg F U pres χ nz t a rt 0 (by
        simpa only [Nat.add_zero,pow_one] using hermitianPencilSum_regular (k:=k) (U t) (U a) rt regular)
    apply (hermitianFrame_errorNorm deg F U pres ψ nt a t (3*q^9) _ mix joint).trans
    change 2*q^4*(3*q^9)+2*q^(if scalar then 14 else 13 : ℕ)≤8*q^(if bad ∨ scalar then 14 else 13 : ℕ)
    by_cases s : scalar <;> simp only [b,s,false_or,ite_false,ite_true] <;> nlinarith

omit [Fintype E] in
private theorem pairBound (ψ : AddChar k ℂ) (F : Poly k 9) (U : Vec k 9 →ₗ[k] Mat E 3)
    (t a : Vec k 9) (e : ℕ)
    (forward : ‖hermitianFrameError ψ F U t a‖≤8*(Fintype.card k:ℝ)^(9+e))
    (backward : ‖hermitianFrameError ψ F U a t‖≤8*(Fintype.card k:ℝ)^(9+e)) :
    let S := determinantPairedCorrelation ψ (hermitianFramePair U) (centered F Set.univ)
    ‖S t a‖≤16*(Fintype.card k:ℝ)^e ∧ ‖S a t‖≤16*(Fintype.card k:ℝ)^e := by
  intro S
  let q : ℝ := Fintype.card k
  have scale : 8*q^(9+e)=q^9*(8*q^e) := by rw [pow_add]; ring
  have b := determinantReciprocal_normBound k (S t a) (S a t) (8*q^e) (by dsimp [q]; positivity)
    (forward.trans_eq scale) (backward.trans_eq scale)
  simpa only [←mul_assoc,show (2:ℝ)*8=16 by norm_num,q] using b

theorem hermitianFrame_twoTwo [NeZero (2:E)] (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (t a : Vec k 9) (rt : (U t).rank=2) (ra : (U a).rank=2) :
    ‖determinantPairedCorrelation ψ (hermitianFramePair U) (centered F Set.univ) t a‖≤16*(Fintype.card k:ℝ)^
      (if (∃ c : E,U t*U a*U t=c • U t) ∨ (∃ c : E,U a*U t*U a=c • U a) then 5 else 4 : ℕ) := by
  let q : ℝ := Fintype.card k
  have f := hermitianFrame_rankTwoError deg F U pres ψ nt a t ra (fun z ↦ by simp [z] at rt)
  have s := hermitianFrame_rankTwoError deg F U pres ψ nt t a rt (fun z ↦ by simp [z] at ra)
  simp only [rt,ra,show ¬(2:ℕ)=1 by decide,false_and,false_or] at f s
  by_cases ex : (∃ c : E,U t*U a*U t=c • U t) ∨ (∃ c : E,U a*U t*U a=c • U a)
  · rw [ite_eq_left ex]
    have grow : 8*q^13≤8*q^14 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by dsimp [q]; exact_mod_cast (Fintype.card_pos (α:=k))) (show 13≤14 by decide)) (by norm_num)
    apply (pairBound ψ F U t a 5 ?_ ?_).1
    · split_ifs at f <;> first | exact f | exact f.trans grow
    · split_ifs at s <;> first | exact s | exact s.trans grow
  · simp only [ex,ite_false] 
    rw [ite_eq_right (mt Or.inr ex)] at f
    rw [ite_eq_right (mt Or.inl ex)] at s
    exact (pairBound ψ F U t a 4 f s).1

theorem hermitianFrame_twoOne [NeZero (2:E)] (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (t a : Vec k 9) (rt : (U t).rank=2) (ra : (U a).rank=1) :
    let e : ℕ := if U t*U a=0 ∨ U a*U t=0 then 5 else 4
    let S := determinantPairedCorrelation ψ (hermitianFramePair U) (centered F Set.univ)
    ‖S t a‖≤16*(Fintype.card k:ℝ)^e ∧ ‖S a t‖≤16*(Fintype.card k:ℝ)^e := by
  intro e S
  let q : ℝ := Fintype.card k
  have f := hermitianFrame_rankOneError deg F U pres ψ nt a t ra 0 (hermitianLowWeight_minRank _ _ (by omega))
  have fc : ‖hermitianFrameError ψ F U t a‖≤8*q^13 := f.trans (by
    change 7*q^13≤8*q^13; linarith [show 0≤q^13 by dsimp [q]; positivity])
  have s := hermitianFrame_rankTwoError deg F U pres ψ nt t a rt (fun z ↦ by simp [z] at ra)
  by_cases zero : U t*U a=0 ∨ U a*U t=0
  · rw [show e=5 from ite_eq_left zero]
    rw [ite_eq_left (Or.inl ⟨ra,zero⟩)] at s
    exact pairBound ψ F U t a 5 (fc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by dsimp [q]; exact_mod_cast (Fintype.card_pos (α:=k))) (show 13≤14 by decide)) (by norm_num))) s
  · rw [show e=4 from ite_eq_right zero]
    have no := determinantSplit_rankOneCompression _ _ rt ra (mt Or.inl zero) (mt Or.inr zero)
    simp only [zero,and_false,no,or_self,ite_false] at s
    exact pairBound ψ F U t a 4 fc s

theorem hermitianFrame_twoUnit [NeZero (2:E)] (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (t a : Vec k 9) (rt : (U t).rank=2) (unit : IsUnit (U a).det) :
    let S := determinantPairedCorrelation ψ (hermitianFramePair U) (centered F Set.univ)
    let q : ℝ := Fintype.card k
    ‖S t a‖≤24*q^4 ∧ ‖S a t‖≤16*q^(if ∃ c : E,U t*U a*U t=c • U t then 5 else 4 : ℕ) := by
  intro S q
  have rq : (U t*U a).rank=2 := (rank_mul_eq_left_of_isUnit_det (U a) _ unit).trans rt
  have no := determinantSplit_singularNonscalar (U t*U a) (by omega) (by omega)
  have high : ¬(U a).rank=1 := fun one ↦ unit.ne_zero ((determinantSplit_singularRank _).mpr (by omega))
  have cap (z : E) (_ : z≠0) : ‖hermitianLowWeight k (U t*U a-z • 1)‖≤q^1 := by
    simpa only [q,pow_one] using hermitianLowWeight_nonscalar (k:=k) _ no z
  have f : ‖hermitianFrameError ψ F U t a‖≤8*q^13 :=
    (hermitianFrame_errorNorm deg F U pres ψ nt t a (4*q^9) 0
      (fun χ nz ↦ hermitianFrame_mixedUnit deg F U pres χ nz a t unit 1 cap)
      (by rw [hermitianFrame_intersectionUnit ψ U a t unit,norm_zero])).trans_eq (by dsimp only [q]; ring)
  have s := hermitianFrame_rankTwoError deg F U pres ψ nt t a rt (fun z ↦ unit.ne_zero (by simp [z]))
  simp only [high,false_and,false_or] at s
  by_cases ex : ∃ c : E,U t*U a*U t=c • U t
  · rw [ite_eq_left ex] at s ⊢
    have grow : 8*q^13≤8*q^14 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by dsimp [q]; exact_mod_cast (Fintype.card_pos (α:=k))) (show 13≤14 by decide)) (by norm_num)
    have both := pairBound ψ F U t a 5 (f.trans grow) s
    have swap : ‖S a t‖≤q*(16*q^4) := both.2.trans_eq (by dsimp only [q]; ring)
    have err : ‖hermitianFrameError ψ F U t a‖≤q^9*(8*q^4) := f.trans_eq (by ring)
    exact ⟨(determinantReciprocal_transfer k (S t a) (S a t) _ _ swap err).trans_eq (by ring),both.2⟩
  · rw [ite_eq_right ex] at s ⊢
    have b := pairBound ψ F U t a 4 f s
    exact ⟨b.1.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)),b.2⟩

end DimensionGrowth
