/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.PrimeIdealDivisorSum
public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.IdealZetaContinuation
public import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Deriv

/-! The number-field von Mangoldt coefficient, grouped at an exact absolute
norm. Divisibility in the ideal monoid gives the Dirichlet convolution of
this coefficient with the coefficients of the Dedekind zeta function. -/

public noncomputable section
open NumberField Finset Filter Asymptotics
open scoped BigOperators nonZeroDivisors LSeries.notation Classical
namespace DimensionGrowth
variable (K : Type) [Field K] [NumberField K]

private abbrev powerSize (a : Σ _ : Ideal (𝓞 K), ℕ) := a.1.absNorm^a.2

@[expose] def idealMangoldtCoeff (n : ℕ) : ℝ :=
  ∑ a ∈ (primeIdealPowersUpTo K n).filter (fun a ↦ a.1.absNorm^a.2 = n), Real.log a.1.absNorm

private theorem primePowerNorm_fibre {d n : ℕ} (hdn : d ≤ n) :
    (primeIdealPowersUpTo K n).filter (fun a ↦ powerSize K a = d) =
      (primeIdealPowersUpTo K d).filter (fun a ↦ powerSize K a = d) := by
  classical
  ext ⟨P,j⟩
  simp only [mem_filter, mem_primeIdealPowersUpTo, Nat.cast_le, powerSize]
  grind

theorem idealMangoldtCoeff_nonneg (n : ℕ) : 0 ≤ idealMangoldtCoeff K n := by
  apply sum_nonneg
  intro a ha
  obtain ⟨nz, prime, _, _⟩ := (mem_primeIdealPowersUpTo K n a.1 a.2).mp (mem_filter.mp ha).1
  exact Real.log_nonneg (by exact_mod_cast one_le_two.trans (primeIdeal_two_le_norm K nz prime))

theorem idealMangoldtCoeff_sum_mul (n : ℕ) (w : ℕ → ℝ) :
    ∑ d ∈ Icc 0 n, idealMangoldtCoeff K d * w d =
      ∑ a ∈ primeIdealPowersUpTo K n, Real.log a.1.absNorm * w (a.1.absNorm^a.2) := by
  classical
  have maps (a) (ha : a ∈ primeIdealPowersUpTo K n) : powerSize K a ∈ Icc 0 n :=
    mem_Icc.mpr ⟨Nat.zero_le _, Nat.cast_le.mp ((mem_primeIdealPowersUpTo K n _ _).mp ha).2.2.2⟩
  rw [← sum_fiberwise_of_maps_to maps (fun a ↦ Real.log a.1.absNorm * w (powerSize K a))]
  apply sum_congr rfl
  intro d hd
  rw [primePowerNorm_fibre K (mem_Icc.mp hd).2, idealMangoldtCoeff, sum_mul]
  exact sum_congr rfl fun a ha ↦ by rw [(mem_filter.mp ha).2]

theorem idealMangoldtCoeff_sum (n : ℕ) :
    ∑ d ∈ Icc 0 n, idealMangoldtCoeff K d =
      ∑ a ∈ primeIdealPowersUpTo K n, Real.log a.1.absNorm := by
  simpa using idealMangoldtCoeff_sum_mul K n (fun _ ↦ 1)

private def idealFibre (n : ℕ) :=
  (integralIdealsUpTo K n).filter (fun I : (Ideal (𝓞 K))⁰ ↦ (I : Ideal (𝓞 K)).absNorm = n)

private theorem mem_idealFibre (I : (Ideal (𝓞 K))⁰) (n : ℕ) :
    I ∈ idealFibre K n ↔ I.val.absNorm = n := by
  simp only [idealFibre, mem_filter, mem_integralIdealsUpTo, Nat.cast_le, and_iff_right_iff_imp]
  exact Eq.le

private theorem idealFibre_multiples (J : (Ideal (𝓞 K))⁰) (n : ℕ) :
    ((idealFibre K n).filter (fun I : (Ideal (𝓞 K))⁰ ↦ J.val ∣ I.val)).card =
      if J.val.absNorm ∣ n then (idealFibre K (n/J.val.absNorm)).card else 0 := by
  classical
  split_ifs with hd
  · symm
    have pos := Ideal.absNorm_pos_of_nonZeroDivisors J
    have sizes (H : (Ideal (𝓞 K))⁰) : J*H ∈ idealFibre K n ↔ H ∈ idealFibre K (n/J.val.absNorm) := by
      rw [mem_idealFibre, mem_idealFibre, Submonoid.coe_mul, map_mul]
      constructor
      · intro eq
        rw [← eq, Nat.mul_div_cancel_left _ pos]
      · intro eq
        rw [eq, Nat.mul_div_cancel' hd]
    apply card_bij (fun H _ ↦ J*H)
    · exact fun H hH ↦ mem_filter.mpr ⟨(sizes H).mpr hH, dvd_mul_right ..⟩
    · exact fun _ _ _ _ h ↦ mul_left_cancel h
    · intro I hI
      obtain ⟨hi, div⟩ := mem_filter.mp hI
      obtain ⟨H,rfl⟩ := nonZeroDivisors_dvd_iff_dvd_coe.mpr div
      exact ⟨H,(sizes H).mp hi,rfl⟩
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro I hI
    obtain ⟨hi, div⟩ := mem_filter.mp hI
    exact hd ((mem_idealFibre K I n).mp hi ▸ map_dvd Ideal.absNorm div)

/-- Group the log-norm divisor identity at each positive integer. The
zero-norm ideal makes no contribution to the associated L-series. -/
theorem idealMangoldt_convolution (n : ℕ) :
    LSeries.convolution (idealMangoldtCoeff K)
        (fun m ↦ (Nat.card {I : Ideal (𝓞 K) // I.absNorm = m} : ℝ)) n =
      Real.log n * Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let powers := primeIdealPowersUpTo K n
  let divisors := powers.filter (fun a ↦ powerSize K a ∣ n)
  let w (a : Σ _ : Ideal (𝓞 K), ℕ) := Real.log a.1.absNorm
  let count (m : ℕ) : ℝ := (idealFibre K m).card
  have eqCount {m : ℕ} (hm : 0 < m) : count m = Nat.card {I : Ideal (𝓞 K) // I.absNorm = m} :=
    Nat.cast_inj.mpr (integralIdealsOfNorm_card K hm le_rfl)
  have left (I) (hi : I ∈ idealFibre K n) : Real.log n =
      ∑ a ∈ powers, if a.1^a.2 ∣ I.val then w a else 0 := by
    rw [← (mem_idealFibre K I n).mp hi]
    exact idealLogNorm_eq_primePowerDivisors K n I (mem_filter.mp hi).1
  have one (a) (ha : a ∈ powers) :
      (∑ I ∈ idealFibre K n, if a.1^a.2 ∣ I.val then w a else 0) =
        (if powerSize K a ∣ n then w a * count (n/powerSize K a) else 0) := by
    obtain ⟨nz,_,_,_⟩ := (mem_primeIdealPowersUpTo K n a.1 a.2).mp ha
    let J : (Ideal (𝓞 K))⁰ := ⟨a.1^a.2, mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ nz)⟩
    change (∑ I ∈ idealFibre K n, if J.val ∣ I.val then w a else 0) = _
    rw [← sum_filter, sum_const, nsmul_eq_mul, idealFibre_multiples]
    simp only [J, powerSize, map_pow, Nat.cast_ite, Nat.cast_zero, count]
    split_ifs <;> ring
  have maps (a) (ha : a ∈ divisors) : powerSize K a ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨(mem_filter.mp ha).2,hn⟩
  symm
  calc _ = ∑ I ∈ idealFibre K n, Real.log n := by rw [sum_const, nsmul_eq_mul, ← eqCount hn.bot_lt]; ring
    _ = ∑ a ∈ powers, if powerSize K a ∣ n then w a*count (n/powerSize K a) else 0 := by
      rw [sum_congr rfl left, sum_comm]
      exact sum_congr rfl one
    _ = ∑ a ∈ divisors, w a*count (n/powerSize K a) := (sum_filter ..).symm
    _ = ∑ d ∈ n.divisors, idealMangoldtCoeff K d * count (n/d) := by
      rw [← sum_fiberwise_of_maps_to maps]
      apply sum_congr rfl
      intro d hd
      have dv : d ∣ n := Nat.dvd_of_mem_divisors hd
      have eqFilt : divisors.filter (fun a ↦ powerSize K a = d) =
          (primeIdealPowersUpTo K d).filter (fun a ↦ powerSize K a = d) := by
        rw [← primePowerNorm_fibre K (Nat.le_of_dvd hn.bot_lt dv)]
        ext a
        simp only [divisors, mem_filter, powers]
        exact ⟨fun h ↦ ⟨h.1.1,h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ dv⟩, h.2⟩⟩
      rw [idealMangoldtCoeff, sum_mul, ← eqFilt]
      exact sum_congr rfl fun a ha ↦ by rw [(mem_filter.mp ha).2]
    _ = _ := by
      rw [LSeries.convolution_def]
      dsimp only
      rw [Nat.sum_divisorsAntidiagonal (fun d m ↦ idealMangoldtCoeff K d *
        (Nat.card {I : Ideal (𝓞 K) // I.absNorm = m} : ℝ))]
      apply sum_congr rfl
      intro d hd
      rw [eqCount (Nat.div_pos (Nat.le_of_dvd hn.bot_lt (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd))]

/-- Absolute convergence of the von Mangoldt series to the right of one. -/
theorem idealMangoldtCoeff_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (idealMangoldtCoeff K n : ℂ)) s := by
  apply LSeriesSummable_of_sum_range_le_and_nonneg (C := (Module.finrank ℤ (𝓞 K) : ℝ)*(Real.log 4+4))
    _ (idealMangoldtCoeff_nonneg K) hs
  intro n
  rcases n with _ | n
  · simp
  have incl : range (n+1) ⊆ Icc 0 (n+1) := fun i hi ↦ mem_Icc.mpr ⟨Nat.zero_le _, (mem_range.mp hi).le⟩
  calc _ ≤ ∑ i ∈ Icc 0 (n+1), idealMangoldtCoeff K i :=
           sum_le_sum_of_subset_of_nonneg incl (fun i _ _ ↦ idealMangoldtCoeff_nonneg K i)
    _ = _ := idealMangoldtCoeff_sum K _
    _ ≤ _ := (primeIdealPowers_chebyshev K (show 1 ≤ ((n+1:ℕ):ℝ) by exact_mod_cast Nat.le_add_left 1 n)).trans_eq
      (mul_assoc ..).symm

/-- The arithmetic identity for the logarithmic derivative on `Re s > 1`,
in a form that does not require division by zeta. -/
theorem idealZeta_hasDerivAt_mangoldt {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (dedekindZeta K) (-(LSeries (fun n ↦ (idealMangoldtCoeff K n : ℂ)) s *
      dedekindZeta K s)) s := by
  let a (n : ℕ) : ℂ := Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}
  let b (n : ℕ) : ℂ := idealMangoldtCoeff K n
  have abscissa : LSeries.abscissaOfAbsConv a ≤ (1:ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun y hy ↦ idealNormCoeff_summable K (s := y) hy)
  have conv : b ⍟ a = LSeries.logMul a := by
    funext n
    have h := congrArg (fun r : ℝ ↦ (r:ℂ)) (idealMangoldt_convolution K n)
    simp only [LSeries.convolution_def, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] at h
    rw [LSeries.convolution_def]
    change (∑ p ∈ n.divisorsAntidiagonal, b p.1*a p.2) = Complex.log n*a n
    rw [Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast] at h
    exact h
  have diff := LSeries_hasDerivAt (abscissa.trans_lt (by exact_mod_cast hs))
  rw [← conv, LSeries_convolution' (idealMangoldtCoeff_summable K hs) (idealNormCoeff_summable K hs)] at diff
  exact diff

end DimensionGrowth
