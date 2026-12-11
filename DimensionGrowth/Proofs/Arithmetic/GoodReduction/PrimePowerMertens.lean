/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.PrimeIdealDivisorSum
public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.MertensDyadic

/-! The two evaluations of the sum of log ideal norms. The constants depend
on the fixed field and work at every inclusive real cutoff at least one. -/

public noncomputable section
open NumberField Finset
open scoped BigOperators nonZeroDivisors
namespace DimensionGrowth
variable (K : Type) [Field K] [NumberField K]

private theorem logIdealSum_error {D : ℝ} (hD : 0 ≤ D)
    (growth : ∀ x, 1 ≤ x → ((integralIdealsUpTo K x).card : ℝ) ≤ D*x) :
    ∃ C ≥ (0 : ℝ), ∀ x, 1 ≤ x →
      |(∑ I ∈ integralIdealsUpTo K x, Real.log (I : Ideal (𝓞 K)).absNorm) -
        (integralIdealsUpTo K x).card * Real.log x| ≤ C*x := by
  let N (I : (Ideal (𝓞 K))⁰) : ℝ := (I : Ideal (𝓞 K)).absNorm
  have size (I : (Ideal (𝓞 K))⁰) : 1 ≤ N I := by
    dsimp [N]
    exact_mod_cast (show 1 ≤ (I : Ideal (𝓞 K)).absNorm from Ideal.absNorm_pos_of_nonZeroDivisors I)
  obtain ⟨C, hC, bound⟩ := weightedNormCutoff (integralIdealsUpTo K) (fun _ ↦ True)
    N (fun _ ↦ 1) (fun x I ↦ by simp [N]) (fun I _ ↦ size I) (fun _ _ ↦ zero_le_one) hD
    (fun x hx ↦ by simpa using growth x hx) (θ := 1/2) (by norm_num) (by norm_num)
  refine ⟨2*C, by positivity, fun x hx ↦ ?_⟩
  have hx0 := zero_lt_one.trans_le hx
  have diff : (integralIdealsUpTo K x).card * Real.log x -
      (∑ I ∈ integralIdealsUpTo K x, Real.log (N I)) =
      ∑ I ∈ integralIdealsUpTo K x, Real.log (x/N I) := by
    simp_rw [Real.log_div hx0.ne' (zero_lt_one.trans_le (size _)).ne']
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [abs_sub_comm, diff, abs_of_nonneg (sum_nonneg (fun I hI ↦ Real.log_nonneg
    ((one_le_div (zero_lt_one.trans_le (size I))).mpr ((mem_integralIdealsUpTo K x I).mp hI))))]
  calc _ ≤ ∑ I ∈ integralIdealsUpTo K x, 2*(x/N I)^(1/2 : ℝ) := by
           apply sum_le_sum
           intro I _
           have h := Real.log_le_rpow_div (div_nonneg hx0.le (zero_le_one.trans (size I)))
             (show (0:ℝ) < 1/2 by norm_num)
           linarith
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa using bound x hx0.le) zero_le_two

private abbrev Power (K : Type) [Field K] [NumberField K] := Σ _ : Ideal (𝓞 K), ℕ
private abbrev powerNorm (a : Power K) : ℝ := (a.1.absNorm : ℝ)^a.2
private abbrev powerWeight (a : Power K) := Real.log a.1.absNorm

private theorem divisorSum_error {ρ A θ : ℝ} (hA : 0 ≤ A) (hθ : 0 ≤ θ) (hlt : θ < 1)
    (estimate : ∀ x, 1 ≤ x → |((integralIdealsUpTo K x).card : ℝ) - ρ*x| ≤ A*x^θ) :
    ∃ C ≥ (0 : ℝ), ∀ x, 1 ≤ x →
      |(∑ I ∈ integralIdealsUpTo K x, Real.log (I : Ideal (𝓞 K)).absNorm) -
        ρ*x*(∑ a ∈ primeIdealPowersUpTo K x, powerWeight K a / powerNorm K a)| ≤ C*x := by
  let valid (a : Power K) := a.1 ≠ ⊥ ∧ a.1.IsPrime ∧ 1 ≤ a.2
  have mem (x : ℝ) (a : Power K) : a ∈ primeIdealPowersUpTo K x ↔
      valid a ∧ powerNorm K a ≤ x := by
    obtain ⟨P,j⟩ := a
    simp only [mem_primeIdealPowersUpTo, valid, powerNorm, Nat.cast_pow, and_assoc]
  have size (a : Power K) (ok : valid a) : 1 ≤ powerNorm K a := by
    have hn : 1 ≤ (a.1.absNorm : ℝ) := by exact_mod_cast (primeIdeal_two_le_norm K ok.1 ok.2.1).trans' (by decide : 1 ≤ 2)
    exact one_le_pow₀ hn
  have weight (a : Power K) (ok : valid a) : 0 ≤ powerWeight K a :=
    Real.log_nonneg (by exact_mod_cast (primeIdeal_two_le_norm K ok.1 ok.2.1).trans' (by decide : 1 ≤ 2))
  obtain ⟨C, hC, bound⟩ := weightedNormCutoff (primeIdealPowersUpTo K) valid
    (powerNorm K) (powerWeight K) mem size weight
    (D := (Module.finrank ℤ (𝓞 K) : ℝ)*(Real.log 4+4)) (by positivity)
    (fun x hx ↦ (primeIdealPowers_chebyshev K hx).trans_eq (mul_assoc ..).symm) hθ hlt
  refine ⟨A*C, mul_nonneg hA hC, fun x hx ↦ ?_⟩
  rw [integralIdeal_logSum_eq_primePowers, mul_sum, ← sum_sub_distrib]
  calc _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ primeIdealPowersUpTo K x, A*(powerWeight K a * (x/powerNorm K a)^θ) := by
      apply sum_le_sum
      intro a ha
      obtain ⟨ok, cutoff⟩ := (mem x a).mp ha
      have positive := zero_lt_one.trans_le (size a ok)
      change |powerWeight K a * ((integralIdealsUpTo K (x/powerNorm K a)).card : ℝ) -
        ρ*x*(powerWeight K a / powerNorm K a)| ≤ _
      rw [show powerWeight K a * ((integralIdealsUpTo K (x/powerNorm K a)).card : ℝ) -
          ρ*x*(powerWeight K a / powerNorm K a) = powerWeight K a *
            (((integralIdealsUpTo K (x/powerNorm K a)).card : ℝ) - ρ*(x/powerNorm K a)) by ring,
        abs_mul, abs_of_nonneg (weight a ok), mul_left_comm]
      exact mul_le_mul_of_nonneg_left (estimate _ ((one_le_div positive).mpr cutoff)) (weight a ok)
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (bound x (zero_le_one.trans hx)) hA

/-- The first Mertens estimate over all positive prime powers, with the
weight of the base prime and an error uniform in the real cutoff. -/
theorem primeIdealPowers_mertens :
    ∃ C ≥ (0 : ℝ), ∀ x, 1 ≤ x →
      |(∑ a ∈ primeIdealPowersUpTo K x, Real.log a.1.absNorm / (a.1.absNorm : ℝ)^a.2) -
        Real.log x| ≤ C := by
  let d : ℝ := Module.finrank ℚ K
  have hd : 1 ≤ d := by
    dsimp [d]
    exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
  have hd0 := zero_lt_one.trans_le hd
  let θ := 1-d⁻¹
  have ht : 0 ≤ θ := sub_nonneg.mpr ((inv_le_one₀ hd0).mpr hd)
  have ht1 : θ < 1 := sub_lt_self 1 (inv_pos.mpr hd0)
  obtain ⟨ρ,A,hρ,hA,estimate⟩ := integralIdealsUpTo_powerSaving K
  obtain ⟨C, hC, hlog⟩ := logIdealSum_error K (show 0 ≤ ρ+A by positivity)
    (fun t ht' ↦ by
      have h := (abs_le.mp (estimate t ht')).2
      have hp : t^θ ≤ t := Real.rpow_le_self_of_one_le ht' ht1.le
      change ((integralIdealsUpTo K t).card : ℝ) - ρ*t ≤ A*t^θ at h
      nlinarith [mul_le_mul_of_nonneg_left hp hA])
  obtain ⟨E, hE, hdiv⟩ := divisorSum_error K hA ht ht1 estimate
  refine ⟨(E+C+A*d)/ρ, by positivity, fun x hx ↦ ?_⟩
  have hx0 := zero_lt_one.trans_le hx
  let W := ∑ a ∈ primeIdealPowersUpTo K x, powerWeight K a / powerNorm K a
  let L := ∑ I ∈ integralIdealsUpTo K x, Real.log (I : Ideal (𝓞 K)).absNorm
  let count : ℝ := (integralIdealsUpTo K x).card
  have hmain : |(count-ρ*x)*Real.log x| ≤ A*d*x := by
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg hx)]
    calc _ ≤ A*x^θ * (x^d⁻¹/d⁻¹) := mul_le_mul (estimate x hx)
              (Real.log_le_rpow_div hx0.le (inv_pos.mpr hd0)) (Real.log_nonneg hx) (by positivity)
      _ = A*d*(x^θ*x^d⁻¹) := by rw [div_inv_eq_mul]; ring
      _ = _ := by rw [← Real.rpow_add hx0, show θ+d⁻¹ = 1 by dsimp only [θ]; ring, Real.rpow_one]
  have combine : ρ*x*(W-Real.log x) =
      -(L-ρ*x*W) + (L-count*Real.log x) + (count-ρ*x)*Real.log x := by ring
  have logBound : |L-count*Real.log x| ≤ C*x := hlog x hx
  have divisorBound : |L-ρ*x*W| ≤ E*x := hdiv x hx
  have bound : (ρ*x)*|W-Real.log x| ≤ (E+C+A*d)*x := by
    rw [← abs_of_pos (mul_pos hρ hx0), ← abs_mul, combine]
    exact (abs_add_le ..).trans ((add_le_add (abs_add_le ..) hmain).trans (by
      rw [abs_neg]
      linarith only [divisorBound, logBound]))
  change |W-Real.log x| ≤ _
  apply (le_div_iff₀ hρ).mpr
  apply le_of_mul_le_mul_right _ hx0
  linarith only [bound]

end DimensionGrowth
