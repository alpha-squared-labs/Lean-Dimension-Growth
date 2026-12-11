/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.IdealNormConvolution
public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.PrimeIdealTauberian
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Linearity

/-! The series supported on higher prime powers is absolutely and
uniformly convergent on the entire closed half-plane. This uses the same
majorant as the first Mertens estimate, including all residue degrees. -/

public noncomputable section
open NumberField Finset Complex
open scoped BigOperators
namespace DimensionGrowth
variable (K : Type) [Field K] [NumberField K]

private theorem higherPower_weighted (N : ℕ) (w : ℕ → ℝ) :
    ∑ d ∈ Icc 0 N, (idealMangoldtCoeff K d-primeIdealLogCoeff K d)*w d =
      ∑ P ∈ (primesUpTo_finite K N).toFinset,
        ∑ j ∈ Ico 2 (Nat.log P.absNorm N+1), Real.log P.absNorm*w (P.absNorm^j) := by
  simp_rw [sub_mul]
  have prime := primeIdealLogCoeff_sum_mul K (x := (N:ℝ)) (Nat.cast_nonneg N) w
  rw [Nat.floor_natCast] at prime
  rw [sum_sub_distrib, idealMangoldtCoeff_sum_mul, prime, primeIdealPowersUpTo, sum_sigma, ← sum_sub_distrib]
  apply sum_congr rfl
  intro P hp
  obtain ⟨nz,pr,cut⟩ := (primesUpTo_finite K N).mem_toFinset.mp hp
  have hm : 1 ≤ Nat.log P.absNorm N := Nat.le_log_of_pow_le (primeIdeal_two_le_norm K nz pr)
    (by simpa using Nat.cast_le.mp cut)
  let m := Nat.log P.absNorm N
  have interval : Ioc 1 m = Ico 2 (m+1) := by ext j; simp only [mem_Ioc,mem_Ico]; omega
  change (∑ j ∈ Icc 1 (Nat.log P.absNorm ⌊(N:ℝ)⌋₊), Real.log P.absNorm*w (P.absNorm^j)) -
    Real.log P.absNorm*w P.absNorm = _
  rw [Nat.floor_natCast, Icc_eq_cons_Ioc hm, sum_cons, pow_one, add_sub_cancel_left, interval]

private theorem higherPower_nonneg (n : ℕ) : 0 ≤ idealMangoldtCoeff K n-primeIdealLogCoeff K n := by
  have h := higherPower_weighted K n (fun d ↦ if d = n then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_Icc, Nat.zero_le, le_rfl, and_self,
    ↓reduceIte] at h
  rw [h]
  apply sum_nonneg
  intro P hp
  obtain ⟨nz,pr,_⟩ := (primesUpTo_finite K n).mem_toFinset.mp hp
  have size := (by decide : 1 ≤ 2).trans (primeIdeal_two_le_norm K nz pr)
  exact sum_nonneg fun j _ ↦ ite_nonneg (Real.log_nonneg (by exact_mod_cast size)) le_rfl

/-- At exponent one the higher-power coefficients, divided by their
integer index, already form a summable nonnegative series. -/
theorem idealHigherPowers_summable_one :
    Summable (fun n : ℕ ↦ (idealMangoldtCoeff K n-primeIdealLogCoeff K n)/(n:ℝ)) := by
  obtain ⟨C, _, bound⟩ := primeIdealHigherPowers_bounded K
  have positive (n : ℕ) := div_nonneg (higherPower_nonneg K n) (Nat.cast_nonneg (α := ℝ) n)
  apply summable_of_sum_range_le positive (c := C)
  intro N
  have subset : range N ⊆ Icc 0 N := fun d hd ↦ mem_Icc.mpr ⟨Nat.zero_le _, (mem_range.mp hd).le⟩
  refine (sum_le_sum_of_subset_of_nonneg subset (fun d _ _ ↦ positive d)).trans ?_
  have eq := higherPower_weighted K N (fun d ↦ (d:ℝ)⁻¹)
  simp only [← div_eq_mul_inv, Nat.cast_pow] at eq
  rw [eq]
  simpa only [Nat.floor_natCast] using bound N

/-- Absolute convergence at one gives a single summable majorant on
`Re s ≥ 1` for the difference of the prime-power and prime series. -/
theorem idealHigherPowers_continuousOn :
    ContinuousOn (LSeries (fun n ↦ ((idealMangoldtCoeff K n-primeIdealLogCoeff K n : ℝ) : ℂ)))
      {s : ℂ | 1 ≤ s.re} := by
  let f (n : ℕ) : ℂ := (idealMangoldtCoeff K n-primeIdealLogCoeff K n : ℝ)
  apply continuousOn_tsum (fun n ↦ (fun s _ ↦ (LSeries.hasDerivAt_term f n s).continuousAt.continuousWithinAt))
    (idealHigherPowers_summable_one K)
  intro n s hs
  refine (LSeries.norm_term_le_of_re_le_re f (s := 1) hs n).trans_eq ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [LSeries.norm_term_eq, hn, ↓reduceIte, one_re, Real.rpow_one, f, Complex.norm_real,
      Real.norm_of_nonneg (higherPower_nonneg K n)]

/-- At an interior point the two L-series split into their prime and
higher-power parts with their original indexing by absolute norm. -/
theorem primeIdealSeries_eq_sub_higher {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (primeIdealLogCoeff K n : ℂ)) s =
      LSeries (fun n ↦ (idealMangoldtCoeff K n : ℂ)) s -
      LSeries (fun n ↦ ((idealMangoldtCoeff K n-primeIdealLogCoeff K n : ℝ) : ℂ)) s := by
  let b := fun n ↦ (idealMangoldtCoeff K n : ℂ)
  let p := fun n ↦ (primeIdealLogCoeff K n : ℂ)
  have hc : LSeriesSummable p s := by
    apply Summable.of_norm_bounded (idealMangoldtCoeff_summable K hs).norm
    intro n
    apply LSeries.norm_term_le
    simpa only [p, Complex.norm_real, Real.norm_of_nonneg (primeIdealLogCoeff_nonneg K n),
      Real.norm_of_nonneg (idealMangoldtCoeff_nonneg K n)] using sub_nonneg.mp (higherPower_nonneg K n)
  have eq : LSeries (fun n ↦ ((idealMangoldtCoeff K n-primeIdealLogCoeff K n : ℝ) : ℂ)) s =
      LSeries b s - LSeries p s := by
    simpa only [b,p,Pi.sub_def,Complex.ofReal_sub] using LSeries_sub (idealMangoldtCoeff_summable K hs) hc
  change LSeries p s = LSeries b s - _
  rw [eq]
  ring

end DimensionGrowth
