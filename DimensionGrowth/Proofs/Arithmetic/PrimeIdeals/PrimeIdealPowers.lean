/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.PrimeIdeals
public import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.RamificationInertia.Tower
import Mathlib.RingTheory.Ideal.Int

/-! Prime powers of a number field, with the Chebyshev weight of the base prime.
The rational Chebyshev upper bound suffices, including at ramified primes. -/

public noncomputable section
open NumberField Finset
open scoped BigOperators

namespace DimensionGrowth
variable (K : Type) [Field K] [NumberField K]

theorem primeIdeal_two_le_norm {P : Ideal (𝓞 K)} (nz : P ≠ ⊥) (prime : P.IsPrime) :
    2 ≤ P.absNorm := by
  have nonzero := mt Ideal.absNorm_eq_zero_iff.mp nz
  have nonunit := mt Ideal.absNorm_eq_one_iff.mp prime.ne_top
  omega

/-- A pair records the base prime and the positive exponent separately. -/
@[expose] def primeIdealPowersUpTo (x : ℝ) : Finset (Σ _ : Ideal (𝓞 K), ℕ) :=
  (primesUpTo_finite K x).toFinset.sigma fun P ↦ Icc 1 (Nat.log P.absNorm ⌊x⌋₊)

theorem mem_primeIdealPowersUpTo (x : ℝ) (P : Ideal (𝓞 K)) (j : ℕ) :
    ⟨P, j⟩ ∈ primeIdealPowersUpTo K x ↔
      P ≠ ⊥ ∧ P.IsPrime ∧ 1 ≤ j ∧ (P.absNorm ^ j : ℕ) ≤ x := by
  rw [primeIdealPowersUpTo, mem_sigma, Set.Finite.mem_toFinset, mem_Icc]
  constructor
  · rintro ⟨⟨nz, prime, small⟩, hj, lim⟩
    have two := primeIdeal_two_le_norm K nz prime
    have hN := Nat.le_floor small
    have hx : 0 ≤ x := (Nat.cast_nonneg _).trans small
    exact ⟨nz, prime, hj, (Nat.le_floor_iff hx).mp (Nat.pow_le_of_le_log (by omega) lim)⟩
  · rintro ⟨nz, prime, hj, small⟩
    have two := primeIdeal_two_le_norm K nz prime
    have lePow : P.absNorm ≤ P.absNorm^j := Nat.le_self_pow (by omega) _
    exact ⟨⟨nz, prime, (by exact_mod_cast lePow : (P.absNorm : ℝ) ≤ (P.absNorm^j : ℕ)).trans small⟩,
      hj, Nat.le_log_of_pow_le (b := P.absNorm) two (Nat.le_floor small)⟩

/-- Each prime above `p` contributes at most `log p * ⌊log_p x⌋` over all
its powers. Grouping by `p` compares the full ideal sum with rational ψ. -/
theorem primeIdealPowers_chebyshev {x : ℝ} (hx : 1 ≤ x) :
    ∑ A ∈ primeIdealPowersUpTo K x, Real.log A.1.absNorm ≤
      (Module.finrank ℤ (𝓞 K) : ℝ) * ((Real.log 4 + 4)*x) := by
  classical
  let N := ⌊x⌋₊
  let S := (primesUpTo_finite K x).toFinset
  let below (P : Ideal (𝓞 K)) := (P.under ℤ).absNorm
  let w (p : ℕ) := (Nat.log p N : ℝ) * Real.log p
  have Npos : 0 < N := (Nat.one_le_floor_iff _).mpr hx
  have members (P) (hP : P ∈ S) := (primesUpTo_finite K x).mem_toFinset.mp hP
  have rational (P) (hP : P ∈ S) : (below P).Prime ∧
      below P ^ P.inertiaDeg ℤ = P.absNorm ∧ 0 < P.inertiaDeg ℤ := by
    obtain ⟨nz, pr, _⟩ := members P hP
    have : P.IsPrime := pr
    have : NeZero P := ⟨nz⟩
    exact ⟨Nat.absNorm_under_prime P, Ideal.absNorm_pow_inertiaDeg (P.under ℤ) P, P.inertiaDeg_pos ℤ⟩
  have maps (P) (hP : P ∈ S) : below P ∈ Nat.primesLE N := by
    obtain ⟨prime, powEq, pos⟩ := rational P hP
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_self_pow pos.ne' _).trans
      (powEq ▸ Nat.le_floor (members P hP).2.2), prime⟩
  have term (P) (hP : P ∈ S) :
      (Nat.log P.absNorm N : ℝ)*Real.log P.absNorm ≤ w (below P) := by
    obtain ⟨prime, powEq, _⟩ := rational P hP
    have exps : P.inertiaDeg ℤ * Nat.log P.absNorm N ≤ Nat.log (below P) N := by
      apply Nat.le_log_of_pow_le prime.one_lt
      rw [pow_mul, powEq]
      exact Nat.pow_log_le_self _ Npos.ne'
    have logEq : Real.log P.absNorm = P.inertiaDeg ℤ * Real.log (below P) := by
      rw [← powEq, Nat.cast_pow, Real.log_pow]
    rw [logEq, mul_left_comm, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast prime.one_lt.le))
    exact_mod_cast exps
  calc
    _ = ∑ P ∈ S, (Nat.log P.absNorm N : ℝ)*Real.log P.absNorm := by
      rw [primeIdealPowersUpTo, sum_sigma]
      simp [S, N, Nat.card_Icc]
    _ ≤ ∑ P ∈ S, w (below P) := sum_le_sum term
    _ = ∑ p ∈ Nat.primesLE N, ∑ P ∈ S.filter (fun P ↦ below P = p), w p := by
      conv_lhs => rw [← sum_fiberwise_of_maps_to maps (fun P ↦ w (below P))]
      exact sum_congr rfl fun p _ ↦ sum_congr rfl fun P hP ↦ congrArg w (mem_filter.mp hP).2
    _ ≤ ∑ p ∈ Nat.primesLE N, (Module.finrank ℤ (𝓞 K) : ℝ)*w p := by
      apply sum_le_sum
      intro p hp
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (primeIdeal_fiber_card K S
        (fun P hP ↦ (members P hP).2.1) p))
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast
        (Nat.prime_of_mem_primesLE hp).one_lt.le))
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      change (∑ p ∈ Nat.primesLE N, (Nat.log p N : ℝ)*Real.log p) ≤ _
      rw [← Chebyshev.psi_eq_sum_mul_log_prime, ← Chebyshev.psi_eq_psi_coe_floor]
      exact Chebyshev.psi_le_const_mul_self (zero_le_one.trans hx)

end DimensionGrowth
