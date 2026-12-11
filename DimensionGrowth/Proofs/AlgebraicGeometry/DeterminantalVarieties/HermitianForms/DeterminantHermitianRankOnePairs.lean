/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianRankOneLine
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankOnePairs
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitPairErrors
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitZeroSpectrum

/-! Original-coordinate Hermitian estimates for rank pairs (1,1),
(1,3) and (3,1), from the residue-field line and the cofactor pencil. -/

public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

omit [Fintype E] in
theorem hermitianFrame_rankOneIntersectionNorm (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (t a : Vec k 9) (rk : (U t).rank=1) :
    ‖hermitianFrameIntersection ψ U t a‖≤3*(Fintype.card k:ℝ)^13 := by
  let Q : ℂ := Fintype.card k
  let q : ℝ := Fintype.card k
  let w := hermitianFramePair U a t
  let v : ℂ := if w=0 then Q else 0
  have normQ : ‖Q‖=q := Complex.norm_natCast _
  have hv : ‖v‖≤q := by dsimp only [v]; split_ifs <;> simp [normQ,q]
  have c : ‖Q^6-Q^5‖≤q^6 := by
    rw [show Q^6-Q^5=Q^5*(Q-1) by ring,norm_mul,norm_pow,normQ]
    calc
      _ ≤ q^5*q := mul_le_mul_of_nonneg_left (determinantSplit_cardSubOne k) (by dsimp [q]; positivity)
      _ = _ := by ring
  have b : ‖-Q^7+Q^6‖≤q^7 := by
    rw [show -Q^7+Q^6= -(Q*(Q^6-Q^5)) by ring,norm_neg,norm_mul,normQ]
    calc
      _ ≤ q*q^6 := mul_le_mul_of_nonneg_left c (by dsimp [q]; positivity)
      _ = _ := by ring
  have phase : ‖1+ψ (-w)‖≤2 := (norm_add_le _ _).trans (by rw [norm_one,AddChar.norm_apply]; norm_num)
  rw [hermitianFrame_rankOneIntersection deg F U pres ψ nt t a rk]
  change ‖(Q^6-Q^5)^2*v+(Q^6-Q^5)*(-Q^7+Q^6)*(1+ψ (-w))‖≤3*q^13
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_pow]
  calc
    _ ≤ (q^6)^2*q+q^6*q^7*2 := by gcongr
    _ = _ := by ring

theorem hermitianFrame_rankOneError [NeZero (2:E)] (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (t a : Vec k 9) (rk : (U t).rank=1) (e : ℕ) (amp : ‖hermitianLowWeight k (U a)‖≤(Fintype.card k:ℝ)^e) :
    let q : ℝ := Fintype.card k
    let Q : ℂ := Fintype.card k
    let S := determinantPairedCorrelation ψ (hermitianFramePair U) (centered F Set.univ)
    ‖Q^9*S a t-Q^8*S t a‖≤7*q^(13+e) := by
  intro q Q S
  have normQ : ‖Q‖=q := Complex.norm_natCast _
  have one : 1≤q := by dsimp only [q]; exact_mod_cast (Fintype.card_pos (α:=k))
  have mix (χ : AddChar k ℂ) (nz : χ≠1) : ‖hermitianFrameMixed χ F U t a‖≤2*q^(9+e) := by
    rw [hermitianFrame_mixedRankOne deg F U pres χ nz t a rk]
    change ‖Q^6*(Q-1)^2*(Q*hermitianLowWeight k (U a)-1)‖≤_
    have last : ‖Q*hermitianLowWeight k (U a)-1‖≤q*q^e+1 := by
      apply (norm_sub_le _ _).trans
      rw [norm_one,norm_mul,normQ]
      gcongr
    simp only [norm_mul,norm_pow,normQ]
    calc
      _ ≤ q^6*q^2*(q*q^e+1) := by have card := determinantSplit_cardSubOne k; gcongr
      _ ≤ 2*q^(9+e) := by
        rw [pow_add]
        nlinarith [pow_le_pow_right₀ one (show 8≤9 by decide),
          mul_le_mul_of_nonneg_left (one_le_pow₀ one (n:=e)) (pow_nonneg (zero_le_one.trans one) 9)]
  apply (hermitianFrame_errorNorm deg F U pres ψ nt a t (2*q^(9+e)) (3*q^13) mix
    (hermitianFrame_rankOneIntersectionNorm deg F U pres ψ nt t a rk)).trans
  change 2*q^4*(2*q^(9+e))+3*q^13≤7*q^(13+e)
  rw [pow_add,pow_add]
  nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ one (n:=e)) (pow_nonneg (zero_le_one.trans one) 13)]

theorem hermitianFrame_rankOnePairs [NeZero (2:E)] (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (t a : Vec k 9) (rt : (U t).rank=1) (range : (U a).rank=1 ∨ IsUnit (U a).det) :
    let S := determinantPairedCorrelation ψ (hermitianFramePair U) (centered F Set.univ)
    let B := 16*(Fintype.card k:ℝ)^(if (U a).rank=1 then 5 else 4 : ℕ)
    ‖S t a‖≤B ∧ ‖S a t‖≤B := by
  intro S B
  let q : ℝ := Fintype.card k
  let Q : ℂ := Fintype.card k
  have n (s : ℕ) : 0≤q^s := by dsimp only [q]; positivity
  have solve (s : ℕ) (first : ‖Q^9*S t a-Q^8*S a t‖≤8*q^(9+s)) (second : ‖Q^9*S a t-Q^8*S t a‖≤8*q^(9+s)) :
      ‖S t a‖≤16*q^s ∧ ‖S a t‖≤16*q^s := by
    have sc : 8*q^(9+s)=q^9*(8*q^s) := by rw [pow_add]; ring
    have result := determinantReciprocal_normBound k (S t a) (S a t) (8*q^s) (by positivity)
      (first.trans_eq sc) (second.trans_eq sc)
    convert result using 2 <;> ring
  have oneWt (y : Vec k 9) (r : (U y).rank=1) : ‖hermitianLowWeight k (U y)‖≤q^1 := by
    simpa only [r,one_ne_zero,ite_false,ite_true] using hermitianLowWeight_rankBound (k:=k) (U y)
  rcases range with ra|unit
  · change ‖S t a‖≤16*q^(if (U a).rank=1 then 5 else 4 : ℕ) ∧ _
    simp only [ra,ite_true,B]
    refine solve 5 ?_ ?_
    · exact (hermitianFrame_rankOneError deg F U pres ψ nt a t ra 1 (oneWt t rt)).trans (by
        change 7*q^14≤8*q^14; linarith [n 14])
    · exact (hermitianFrame_rankOneError deg F U pres ψ nt t a rt 1 (oneWt a ra)).trans (by
        change 7*q^14≤8*q^14; linarith [n 14])
  · have ar : (U a).rank=3 := by
      have off := mt (determinantSplit_singularRank (U a)).mpr unit.ne_zero
      have bound := (U a).rank_le_width
      omega
    have prod : (U t*U a).rank=1 := (rank_mul_eq_left_of_isUnit_det (U a) _ unit).trans rt
    have ns := determinantSplit_singularNonscalar (U t*U a) (by omega) (by omega)
    simp only [B,ar,show ¬(3:ℕ)=1 by decide,ite_false]
    refine solve 4 ?_ ?_
    · have cap (u : E) (_ : u≠0) : ‖hermitianLowWeight k (U t*U a-u • 1)‖≤q^1 := by
        simpa only [pow_one] using hermitianLowWeight_nonscalar (k:=k) _ ns u
      have err := hermitianFrame_errorNorm deg F U pres ψ nt t a (4*q^(8+1)) 0
        (fun χ nz ↦ hermitianFrame_mixedUnit deg F U pres χ nz a t unit 1 cap)
        (by rw [hermitianFrame_intersectionUnit ψ U a t unit,norm_zero])
      apply err.trans_eq
      change 2*q^4*(4*q^9)+0=8*q^13
      ring
    · have wt : ‖hermitianLowWeight k (U a)‖≤q^0 := by simp [hermitianLowWeight,ar]
      exact (hermitianFrame_rankOneError deg F U pres ψ nt t a rt 0 wt).trans (by
        change 7*q^13≤8*q^13; linarith [n 13])

/-- Both orders of the rank-one/invertible case cost at most 16q⁴.
Two rank-one arguments cost at most 16q⁵. -/
theorem matrixPresentation_hermitianRankOneEstimate [NeZero (2:E)] (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (h l : Vec k 9) (A : Mat E 3) (fixed : frobeniusAdj (k:=k) A=A)
    (trace : ∀ x,algebraMap k E (dot l x)=(A*U x).trace)
    (ranks : ((U h).rank=1 ∧ A.rank=1) ∨ ((U h).rank=1 ∧ IsUnit A.det) ∨ (IsUnit (U h).det ∧ A.rank=1)) :
    ‖correlationFT ψ (centered F Set.univ) h l‖≤16*(residueSize k^3+
      ∑ i ∈ Finset.Icc 4 7,if detExceptional i (U h) A then residueSize k^i else 0) := by
  obtain ⟨a,rfl,pair⟩ := hermitianFrame_pairTrace F U pres ψ h l A fixed trace
  let j : ℕ := if (U h).rank=1 ∧ (U a).rank=1 then 5 else 4
  let q := residueSize k
  let row (i : ℕ) : ℝ := if detExceptional i (U h) (U a) then q^i else 0
  have mem : j∈Finset.Icc 4 7 := by dsimp only [j]; split_ifs <;> decide
  have ex : detExceptional j (U h) (U a) := by
    dsimp only [j]
    split_ifs with both
    · exact Or.inl both.2.le
    · apply Or.inl
      rcases ranks with r|r|r
      · exact (both r).elim
      · exact mul_eq_zero.mpr (Or.inr ((determinantSplit_singularRank _).mpr (by omega)))
      · exact mul_eq_zero.mpr (Or.inl ((determinantSplit_singularRank _).mpr (by omega)))
  have nn (i : ℕ) (_ : i∈Finset.Icc 4 7) : 0≤row i := by dsimp only [row,q,residueSize]; split_ifs <;> positivity
  have b := Finset.single_le_sum (f:=row) nn mem
  rw [show row j=q^j from ite_eq_left ex] at b
  have budget : q^j≤q^3+∑ i ∈ Finset.Icc 4 7,row i := b.trans (le_add_of_nonneg_left (by dsimp [q,residueSize]; positivity))
  rw [pair]
  apply le_trans _ (mul_le_mul_of_nonneg_left budget (by norm_num : (0:ℝ)≤16))
  rcases ranks with r|r|r
  · simpa [j,r,q,residueSize] using (hermitianFrame_rankOnePairs deg F U pres ψ nt h a r.1 (Or.inl r.2)).1
  · simpa [j,r.1,q,residueSize] using (hermitianFrame_rankOnePairs deg F U pres ψ nt h a r.1 (Or.inr r.2)).1
  · simpa [j,r.2,q,residueSize] using (hermitianFrame_rankOnePairs deg F U pres ψ nt a h r.2 (Or.inr r.1)).2

end DimensionGrowth
