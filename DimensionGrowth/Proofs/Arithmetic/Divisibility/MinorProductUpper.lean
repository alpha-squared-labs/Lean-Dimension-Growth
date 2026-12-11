/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.CentreCoefficientHeight
public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.TranslatedEvaluationMinors
import Mathlib.Data.Nat.Choose.Bounds

/-! The global upper estimate for the norm of the ideal of all maximal
evaluation minors, with the weighted height and exact degree sums of the strong coefficient-height cutoff. -/

public noncomputable section
open NumberField MvPolynomial Module
open scoped BigOperators Classical
namespace DimensionGrowth

theorem evaluationMinor_logFactorial {n t m : ℕ} (ht : 1 ≤ t) (hm : m ≤ (t+n).choose n) :
    Real.log m.factorial ≤ (((n:ℝ)+1)*Real.log 2) * ((t:ℝ)*m) := by
  have bound : m.factorial ≤ (2^(t+n))^m :=
    m.factorial_le_pow.trans (Nat.pow_le_pow_left (hm.trans (Nat.choose_le_two_pow _ _)) _)
  have h := Real.log_le_log (by exact_mod_cast m.factorial_pos : (0:ℝ) < m.factorial)
    (show (m.factorial:ℝ) ≤ ((2:ℝ)^(t+n))^m by exact_mod_cast bound)
  simp only [Real.log_pow,Nat.cast_add] at h
  have kt : (t:ℝ)+n ≤ ((n:ℝ)+1)*t := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg n (α := ℝ))
      (sub_nonneg.mpr (show (1:ℝ) ≤ t by exact_mod_cast ht))]
  have log2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith only [h,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right kt log2)
    (Nat.cast_nonneg m (α := ℝ))]

/-- Over every fixed number field, for any fixed positive dimension and
degree, the constant is uniform in the polynomial, the integral rows,
their number, the relative box size and the filtration degree. -/
theorem weightedMinorProductUpper : minorProductUpper := by
  intro K _ _ n e _hn he
  obtain ⟨H,C,hH,hC,centre⟩ := weightedHeight_at_integralCentre K n e
  let k := finrank ℚ K
  let A := (k:ℝ)*(((n:ℝ)+1)*Real.log 2+Real.log (1+H))
  let E := A+Real.log C+1
  have hU : 1 ≤ 1+H := by linarith
  have u := Real.log_nonneg hU
  have c := Real.log_nonneg hC
  have k0 : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hA : 0 ≤ A := mul_nonneg k0 (add_nonneg
    (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))) u)
  have hE : 0 ≤ E := by dsimp [E]; linarith
  refine ⟨E,?_⟩
  intro g T t dg hT het
  let h := t-e
  let s := (h+n).choose n
  let m := (t+n).choose n-s
  change ∀ x : Fin m → _, _ → _ → _
  intro x rows nz
  have ht : h+e = t := Nat.sub_add_cancel het
  have tpos := he.trans het
  have tunit : (1:ℝ) ≤ t := by exact_mod_cast tpos
  have ng : g ≠ 0 := by rintro rfl; simp at dg; omega
  have pT := zero_lt_one.trans_le hT
  let R := T^((k:ℝ)⁻¹)
  have pR : 0 < R := Real.rpow_pos_of_pos pT _
  have powR : R^k = T := Real.rpow_inv_natCast_pow pT.le finrank_pos.ne'
  obtain ⟨y,small,pW,ny,height⟩ := centre g T dg ng hT
  have box (i j) (v : InfinitePlace K) : v ((x i j-y j : Integers K):K) ≤ (1+H)*R := by
    rw [RingOfIntegers.coe_eq_algebraMap,map_sub]
    have xx : v (x i j:K) ≤ R :=
      le_of_pow_le_pow_left₀ finrank_pos.ne' pR.le (((rows i).2.2 j v).trans_eq powR.symm)
    exact (v.val.sub_le_add _ _).trans (by change v (x i j:K)+v (y j:K) ≤ _; linarith only [xx,small j v])
  have ns : s ≤ (t+n).choose n := Nat.choose_le_choose _ (by dsimp [h]; omega)
  have dim : m+Fintype.card (AffineTerms n h) = Fintype.card (AffineTerms n (h+e)) := by
    rw [card_affineTerms,card_affineTerms,ht]
    exact Nat.sub_add_cancel ns
  obtain ⟨D,degS,cap,det⟩ := translatedEvaluation_minorBound dim g dg.le x
    (fun i ↦ (rows i).1) (ht ▸ nz) y ny ((1+H)*R) box
  dsimp only at det
  rw [card_affineTerms,ht] at det
  rw [ht] at degS cap
  let I := monomialIdeal x t
  let J := affineCoefficientIdeal g
  let Y := Ideal.span {eval y g}
  let W := weightedCoefficientHeight g T
  have ip : 0 < (I.absNorm:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp nz)
  have yp : 0 < (Y.absNorm:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp ny))
  have jp : 0 < (J.absNorm:ℝ) := by
    obtain ⟨d,hd⟩ := support_nonempty.mpr ng
    have nJ : J ≠ ⊥ := by
      intro bot
      have mem : g.coeff d ∈ J := Ideal.subset_span (Set.mem_range_self _)
      rw [bot,Submodule.mem_bot] at mem
      exact (mem_support_iff.mp hd) mem
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp nJ)
  have fp : 0 < (m.factorial:ℝ) := by exact_mod_cast m.factorial_pos
  have Upos := (zero_lt_one.trans_le hU)
  have cp := zero_lt_one.trans_le hC
  change (Y.absNorm:ℝ)^s * I.absNorm ≤ ((m.factorial:ℝ)*((1+H)*R)^D)^k*(J.absNorm:ℝ)^s at det
  change W*T^e*J.absNorm ≤ C*Y.absNorm at height
  have hdet := Real.log_le_log (mul_pos (pow_pos yp s) ip) det
  have hheight := Real.log_le_log (mul_pos (mul_pos pW (pow_pos pT e)) jp) height
  rw [Real.log_mul (pow_pos yp s).ne' ip.ne',Real.log_mul (by positivity) (pow_pos jp s).ne',
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_mul fp.ne' (by positivity),Real.log_pow,
    Real.log_mul Upos.ne' pR.ne'] at hdet
  rw [Real.log_mul (mul_pos pW (pow_pos pT e)).ne' jp.ne',Real.log_mul pW.ne' (pow_pos pT e).ne',
    Real.log_pow,Real.log_mul cp.ne' yp.ne'] at hheight
  have logR : (k:ℝ)*Real.log R = Real.log T := by rw [← Real.log_pow,powR]
  have sWeight := mul_le_mul_of_nonneg_left hheight (Nat.cast_nonneg s : (0:ℝ) ≤ s)
  have factorial := mul_le_mul_of_nonneg_left (evaluationMinor_logFactorial tpos
    (show m ≤ (t+n).choose n from Nat.sub_le ..)) k0
  have degreeCost := mul_le_mul_of_nonneg_right (show (D:ℝ) ≤ (t:ℝ)*m by
    rw [mul_comm]; exact_mod_cast cap) (mul_nonneg k0 u)
  have bound : Real.log I.absNorm ≤ ((D:ℝ)-e*s)*Real.log T - s*Real.log W +
      A*((t:ℝ)*m) + Real.log C*s := by
    dsimp only [A]
    linarith only [hdet,sWeight,factorial,degreeCost,congrArg (fun a : ℝ ↦ (D:ℝ)*a) logR]
  have diff : ((n*(t+n).choose (n+1):ℕ):ℝ) - (n*(h+n).choose (n+1):ℕ) = D := by
    apply sub_eq_iff_eq_add.mpr
    exact_mod_cast degS.symm
  have payment : A*((t:ℝ)*m) + Real.log C*s ≤ E*((t:ℝ)*m + m*Real.log (2*t)+s) := by
    have ea : A ≤ E := by dsimp [E]; linarith
    have ec : Real.log C ≤ E := by dsimp [E]; linarith
    have middle := mul_nonneg hE (mul_nonneg (Nat.cast_nonneg m (α := ℝ))
      (Real.log_nonneg (show (1:ℝ) ≤ 2*t by linarith)))
    linarith only [mul_le_mul_of_nonneg_right ea (show 0 ≤ (t:ℝ)*m by positivity),
      mul_le_mul_of_nonneg_right ec (Nat.cast_nonneg s (α := ℝ)),middle]
  change Real.log I.absNorm ≤ (((n*(t+n).choose (n+1):ℕ):ℝ) - (n*(h+n).choose (n+1):ℕ) - e*s) *
    Real.log T - s*Real.log W + E*((t:ℝ)*m + m*Real.log (2*t) + s)
  rw [diff]
  linarith only [bound,payment]

end DimensionGrowth
