/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.PrimePowerMertens
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.PSeries
import TauCeti.NumberTheory.RamificationInertia.Tower
import Mathlib.RingTheory.Ideal.Int

/-! Removing the higher powers from the number-field Mertens sum. Each
rational prime has at most the field degree many primes above it, and the
remaining majorant is a convergent real `p`-series. -/

public noncomputable section
open NumberField Finset Filter Asymptotics
open scoped BigOperators
namespace DimensionGrowth
variable (K : Type) [Field K] [NumberField K]

private theorem higherPowersPerPrime {q : ℝ} (hq : 2 ≤ q) (m : ℕ) :
    (∑ j ∈ Ico 2 (m+1), Real.log q/q^j) ≤ 4*q^(-(3/2) : ℝ) := by
  have hpos : 0 < q := by linarith
  have hinv : q⁻¹ ≤ 1/2 := by simpa only [one_div] using inv_anti₀ zero_lt_two hq
  have truncated := geom_sum_Ico_le_of_lt_one (m := 2) (n := m+1)
    (inv_nonneg.mpr hpos.le) (show q⁻¹ < 1 by linarith)
  have geom : ∑ j ∈ Ico 2 (m+1), q⁻¹^j ≤ 2*(q⁻¹)^2 := by
    refine truncated.trans ((div_le_iff₀ (by linarith)).mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_right hinv (sq_nonneg q⁻¹)]
  calc _ = Real.log q * ∑ j ∈ Ico 2 (m+1), q⁻¹^j := by
            simp only [mul_sum, inv_pow, div_eq_mul_inv]
    _ ≤ Real.log q * (2*(q⁻¹)^2) := mul_le_mul_of_nonneg_left geom (Real.log_nonneg (by linarith))
    _ ≤ (q^(1/2 : ℝ)/(1/2)) * (2*(q⁻¹)^2) := mul_le_mul_of_nonneg_right
            (Real.log_le_rpow_div hpos.le (by norm_num)) (by positivity)
    _ = 4*q^(-(3/2) : ℝ) := by
      rw [show -(3/2 : ℝ) = 1/2-2 by norm_num, Real.rpow_sub hpos, Real.rpow_two]
      ring

/-- The sum over exponents at least two, with the actual field primes and
norm cutoffs, is bounded uniformly in the cutoff. -/
theorem primeIdealHigherPowers_bounded :
    ∃ C ≥ (0 : ℝ), ∀ x : ℝ,
      (∑ P ∈ (primesUpTo_finite K x).toFinset,
        ∑ j ∈ Ico 2 (Nat.log P.absNorm ⌊x⌋₊ + 1), Real.log P.absNorm/(P.absNorm : ℝ)^j) ≤ C := by
  classical
  let rank : ℝ := Module.finrank ℤ (𝓞 K)
  let w (p : ℕ) := (p : ℝ)^(-(3/2) : ℝ)
  have w0 (p : ℕ) : 0 ≤ w p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have conv : Summable w := Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨4*(rank*∑' p, w p), mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg w0)), fun x ↦ ?_⟩
  let S := (primesUpTo_finite K x).toFinset
  let below (P : Ideal (𝓞 K)) := (P.under ℤ).absNorm
  let T := S.image below
  have term (P) (hP : P ∈ S) :
      (∑ j ∈ Ico 2 (Nat.log P.absNorm ⌊x⌋₊ + 1), Real.log P.absNorm/(P.absNorm : ℝ)^j) ≤
        4*w (below P) := by
    obtain ⟨nz, prime, _⟩ := (primesUpTo_finite K x).mem_toFinset.mp hP
    have : P.IsPrime := prime
    have : NeZero P := ⟨nz⟩
    have hprime : (below P).Prime := Nat.absNorm_under_prime P
    have hpq : below P ≤ P.absNorm := (Nat.le_self_pow (P.inertiaDeg_pos ℤ).ne' _).trans_eq
      (Ideal.absNorm_pow_inertiaDeg (P.under ℤ) P)
    exact (higherPowersPerPrime (by exact_mod_cast primeIdeal_two_le_norm K nz prime) _).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hprime.pos)
        (Nat.cast_le.mpr hpq) (by norm_num)) (by norm_num))
  calc _ ≤ ∑ P ∈ S, 4*w (below P) := sum_le_sum term
    _ = 4 * (∑ p ∈ T, ∑ P ∈ S.filter (fun P ↦ below P = p), w p) := by
      rw [← mul_sum]
      congr 1
      rw [← sum_fiberwise_of_maps_to (t := T) (fun P hP ↦ mem_image_of_mem below hP)
        (fun P ↦ w (below P))]
      exact sum_congr rfl fun p _ ↦ sum_congr rfl fun P hP ↦ congrArg w (mem_filter.mp hP).2
    _ ≤ 4*(∑ p ∈ T, rank*w p) := by
      gcongr 4*(∑ p ∈ T, ?_)
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (primeIdeal_fiber_card K S
        (fun P hP ↦ ((primesUpTo_finite K x).mem_toFinset.mp hP).2.1) _)) (w0 _)
    _ ≤ 4*(rank*∑' p, w p) := by
      rw [← mul_sum]
      gcongr
      exact conv.sum_le_tsum _ (fun p _ ↦ w0 p)

/-- First Mertens theorem for every fixed number field, on nonzero prime
ideals (all residue degrees) and with inclusive real cutoffs. -/
theorem primeIdeal_firstMertens :
    ∃ C ≥ (0 : ℝ), ∀ x, 1 ≤ x →
      |(∑ᶠ I ∈ primesUpTo K x, Real.log I.absNorm / I.absNorm) - Real.log x| ≤ C := by
  classical
  obtain ⟨A,hA,hW⟩ := primeIdealPowers_mertens K
  obtain ⟨D,hD,tail⟩ := primeIdealHigherPowers_bounded K
  refine ⟨A+D, add_nonneg hA hD, fun x hx ↦ ?_⟩
  let S := (primesUpTo_finite K x).toFinset
  let m (P : Ideal (𝓞 K)) := Nat.log P.absNorm ⌊x⌋₊
  let R := ∑ P ∈ S, ∑ j ∈ Ico 2 (m P+1), Real.log P.absNorm/(P.absNorm : ℝ)^j
  let W := ∑ a ∈ primeIdealPowersUpTo K x, Real.log a.1.absNorm/(a.1.absNorm : ℝ)^a.2
  have rpos : 0 ≤ R := sum_nonneg fun P hP ↦ sum_nonneg fun j _ ↦ by
    obtain ⟨nz, prime, _⟩ := (primesUpTo_finite K x).mem_toFinset.mp hP
    have hn : 1 ≤ P.absNorm := (by decide : 1 ≤ 2).trans (primeIdeal_two_le_norm K nz prime)
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (pow_nonneg (Nat.cast_nonneg _) _)
  have split : W = (∑ P ∈ S, Real.log P.absNorm / P.absNorm) + R := by
    dsimp only [W, R, primeIdealPowersUpTo]
    rw [sum_sigma, ← sum_add_distrib]
    apply sum_congr rfl
    intro P hP
    obtain ⟨nz, prime, cut⟩ := (primesUpTo_finite K x).mem_toFinset.mp hP
    have hm : 1 ≤ m P := Nat.le_log_of_pow_le (primeIdeal_two_le_norm K nz prime)
      (by simpa using Nat.le_floor cut)
    have interval : Ioc 1 (m P) = Ico 2 (m P+1) := by ext j; simp only [mem_Ioc, mem_Ico]; omega
    change (∑ j ∈ Icc 1 (m P), Real.log P.absNorm/(P.absNorm : ℝ)^j) = _
    rw [Icc_eq_cons_Ioc hm, sum_cons, pow_one, interval]
  rw [finsum_mem_eq_finite_toFinset_sum _ (primesUpTo_finite K x)]
  change |(∑ P ∈ S, Real.log P.absNorm / P.absNorm) - Real.log x| ≤ _
  rw [show (∑ P ∈ S, Real.log P.absNorm / P.absNorm) - Real.log x =
    (W - Real.log x) - R by rw [split]; ring]
  exact (abs_sub ..).trans (add_le_add (hW x hx) ((abs_of_nonneg rpos).le.trans (tail x)))

/-- The Mertens half of the analytic interface at infinity. -/
theorem primeIdeal_firstMertens_isBigO :
    (fun x ↦ (∑ᶠ I ∈ primesUpTo K x, Real.log I.absNorm / I.absNorm) - Real.log x)
      =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨C, _, bound⟩ := primeIdeal_firstMertens K
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simpa only [Real.norm_eq_abs, norm_one, mul_one, abs_one] using bound x hx

/-- The Mertens estimate and a lower bound on the closed dyadic intervals imply
`Claim.primeIdealEstimates`. -/
theorem primeIdealEstimates_of_dyadicLower
    (lower : ∀ (F : Type) [Field F] [NumberField F], ∃ c : ℝ, 0 < c ∧
      ∀ᶠ x : ℝ in atTop, c*x/Real.log x ≤ (primeDyad F x).ncard) :
    Claim.primeIdealEstimates := by
  intro F _ _
  obtain ⟨c, hc, lower⟩ := lower F
  obtain ⟨A, _, mertens⟩ := primeIdeal_firstMertens F
  obtain ⟨x₀, bound⟩ := eventually_atTop.mp (lower.and (eventually_ge_atTop (1 : ℝ)))
  let D := (Module.finrank ℤ (𝓞 F) : ℝ)*Real.sqrt 2
  refine ⟨c, max D A, x₀, hc, fun x hx ↦ ?_⟩
  obtain ⟨hdyad, hx1⟩ := bound x hx
  obtain ⟨finite, high⟩ := primeDyad_nonprime_norm F x
  rw [Real.sqrt_mul zero_le_two, ← mul_assoc] at high
  exact ⟨primeDyad_finite F x, hdyad, ⟨finite, high.trans
    (mul_le_mul_of_nonneg_right (le_max_left D A) (Real.sqrt_nonneg x))⟩,
    (mertens x hx1).trans (le_max_right ..)⟩

end DimensionGrowth
