/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.IdealCountPowerSaving
public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.PrimeIdealPowers
import Mathlib.RingTheory.DedekindDomain.Factorization

/-! Chebyshev's divisor identity on actual nonzero integral ideals. -/

public noncomputable section
open NumberField Finset UniqueFactorizationMonoid
open scoped BigOperators nonZeroDivisors Classical
namespace DimensionGrowth

variable (K : Type) [Field K] [NumberField K]

/-- Multiplication by an ideal counts its multiples exactly, with the
rescaled inclusive cutoff. -/
theorem integralIdealsUpTo_multiples (J : (Ideal (𝓞 K))⁰) (x : ℝ) :
    ((integralIdealsUpTo K x).filter (fun I ↦ (J : Ideal (𝓞 K)) ∣ I.val)).card =
      (integralIdealsUpTo K (x / (J : Ideal (𝓞 K)).absNorm)).card := by
  have pos := Nat.cast_pos (α := ℝ).mpr (Ideal.absNorm_pos_of_nonZeroDivisors J)
  have width (H : (Ideal (𝓞 K))⁰) :
      J*H ∈ integralIdealsUpTo K x ↔ H ∈ integralIdealsUpTo K (x / (J : Ideal (𝓞 K)).absNorm) := by
    rw [mem_integralIdealsUpTo, mem_integralIdealsUpTo, le_div_iff₀ pos, Submonoid.coe_mul,
      map_mul, Nat.cast_mul, mul_comm]
  symm
  apply card_bij (fun H _ ↦ J*H)
  · exact fun H hH ↦ mem_filter.mpr ⟨(width H).mpr hH, dvd_mul_right _ _⟩
  · exact fun _ _ _ _ eq ↦ mul_left_cancel eq
  · intro I hI
    obtain ⟨small, divides⟩ := mem_filter.mp hI
    obtain ⟨H, rfl⟩ := nonZeroDivisors_dvd_iff_dvd_coe.mpr divides
    exact ⟨H, (width H).mp small, rfl⟩

/-- Factor the norm of an individual ideal at any inclusive cutoff containing it. -/
theorem idealLogNorm_eq_primePowerDivisors (x : ℝ) (I : (Ideal (𝓞 K))⁰) (small : I ∈ integralIdealsUpTo K x) :
    Real.log (I : Ideal (𝓞 K)).absNorm = ∑ A ∈ primeIdealPowersUpTo K x,
      if A.1^A.2 ∣ I.val then Real.log A.1.absNorm else 0 := by
  let factors := normalizedFactors I.val
  let S := (primesUpTo_finite K x).toFinset
  have nz : I.val ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
  have normPos := Ideal.absNorm_pos_of_nonZeroDivisors I
  have cutoff := (mem_integralIdealsUpTo K x I).mp small
  have sub : factors.toFinset ⊆ S := by
    intro P hP
    have hm := Multiset.mem_toFinset.mp hP
    obtain ⟨prime, le⟩ := (Ideal.mem_normalizedFactors_iff nz).mp hm
    have hn := Nat.le_of_dvd normPos (Ideal.absNorm_dvd_absNorm_of_le le)
    exact (primesUpTo_finite K x).mem_toFinset.mpr
      ⟨ne_zero_of_mem_normalizedFactors hm, prime, (Nat.cast_le.mpr hn).trans cutoff⟩
  have product : (∏ P ∈ factors.toFinset, (P.absNorm : ℝ)^factors.count P) = I.val.absNorm := by
    exact_mod_cast (show (∏ P ∈ factors.toFinset, P.absNorm^factors.count P) = I.val.absNorm by
      rw [← prod_multiset_map_count, ← map_multiset_prod, Ideal.prod_normalizedFactors_eq_self nz])
  rw [← product, Real.log_prod (fun P hP ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr
    (mt Ideal.absNorm_eq_zero_iff.mp (ne_zero_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hP)))))]
  simp_rw [Real.log_pow]
  rw [primeIdealPowersUpTo, sum_sigma]
  calc
    _ = ∑ P ∈ S, (factors.count P : ℝ) * Real.log P.absNorm :=
      sum_subset sub (fun P _ miss ↦ by simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr miss)])
    _ = _ := by
      apply sum_congr rfl
      intro P hP
      obtain ⟨pnz, prime, _⟩ := (primesUpTo_finite K x).mem_toFinset.mp hP
      have : P.IsPrime := prime
      have equiv (j : ℕ) : P^j ∣ I.val ↔ j ≤ factors.count P := by
        rw [show factors.count P = multiplicity P I.val from Ideal.count_normalizedFactors_eq_multiplicity ..]
        exact (Ideal.finiteMultiplicity prime.ne_top nz).pow_dvd_iff_le_multiplicity
      have lim : factors.count P ≤ Nat.log P.absNorm ⌊x⌋₊ := by
        apply Nat.le_log_of_pow_le (primeIdeal_two_le_norm K pnz prime)
        have hd := (equiv (factors.count P)).mpr le_rfl
        exact (map_pow Ideal.absNorm P _ ▸ Nat.le_of_dvd normPos (map_dvd Ideal.absNorm hd)).trans
          (Nat.le_floor cutoff)
      have interval : (Icc 1 (Nat.log P.absNorm ⌊x⌋₊)).filter (fun j ↦ j ≤ factors.count P) =
          Icc 1 (factors.count P) := by ext j; simp only [mem_filter, mem_Icc]; omega
      change _ = ∑ j ∈ Icc 1 (Nat.log P.absNorm ⌊x⌋₊), if P^j ∣ I.val then Real.log P.absNorm else 0
      simp_rw [equiv]
      rw [← sum_filter, interval, sum_const, nsmul_eq_mul]
      simp [Nat.card_Icc]

/-- The sum of log norms is the sum over prime powers of log of the base
norm times the number of ideals up to the quotient cutoff. -/
theorem integralIdeal_logSum_eq_primePowers (x : ℝ) :
    ∑ I ∈ integralIdealsUpTo K x, Real.log (I : Ideal (𝓞 K)).absNorm =
      ∑ A ∈ primeIdealPowersUpTo K x, Real.log A.1.absNorm *
        (integralIdealsUpTo K (x / (A.1.absNorm : ℝ)^A.2)).card := by
  rw [sum_congr rfl (idealLogNorm_eq_primePowerDivisors K x), sum_comm]
  apply sum_congr rfl
  rintro ⟨P,j⟩ hP
  obtain ⟨nz, _, _, _⟩ := (mem_primeIdealPowersUpTo K x P j).mp hP
  let J : (Ideal (𝓞 K))⁰ := ⟨P^j, mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ nz)⟩
  change (∑ I ∈ integralIdealsUpTo K x, if J.val ∣ I.val then Real.log P.absNorm else 0) = _
  rw [← sum_filter, sum_const, nsmul_eq_mul, integralIdealsUpTo_multiples, mul_comm]
  simp [J, map_pow]

end DimensionGrowth
