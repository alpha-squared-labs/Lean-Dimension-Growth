/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.PrimeIdeals
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes
public import DimensionGrowth.Statements.Lattices
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Prime selection for a polynomially bounded list of nonzero certificates. -/

public noncomputable section
open NumberField Filter Asymptotics
open scoped BigOperators Topology Classical

namespace DimensionGrowth

variable (K : Type) [Field K] [NumberField K]

/-- The degree-one part of the closed norm dyad. -/
@[expose] def degreeOnePrimes (x : ℝ) : Finset (Ideal (Integers K)) :=
  (primeDyad_finite K x).toFinset.filter (fun I ↦ I.absNorm.Prime)

/-- The degree-one pool dominates every strict subpower of its norm
scale, including fixed multiples required by pointwise prime averaging. -/
theorem degreeOnePrimes_powerLower (primes : Claim.primeIdealEstimates) {e : ℝ} (he : e < 1) (D : ℝ) :
    ∀ᶠ x : ℝ in atTop, D*x^e ≤ ((degreeOnePrimes K x).card:ℝ) := by
  obtain ⟨c,C,x₀,hc,est⟩ := primes K
  let g := max e (1/2:ℝ)
  let A := max 0 D + max 0 C + 1
  have ha : 0 < A := by dsimp only [A]; linarith [le_max_left 0 D,le_max_left 0 C]
  have delta : 0 < 1-g := sub_pos.mpr (max_lt he (by norm_num))
  have tiny := (isLittleO_log_rpow_atTop delta).def (div_pos hc ha)
  filter_upwards [eventually_ge_atTop x₀,eventually_gt_atTop (1:ℝ),tiny] with x hx big logBound
  have px := zero_lt_one.trans big
  have pl := Real.log_pos big
  rw [Real.norm_of_nonneg pl.le,Real.norm_of_nonneg (Real.rpow_nonneg px.le _)] at logBound
  have main : A*x^g ≤ c*x/Real.log x := by
    apply (le_div_iff₀ pl).mpr
    calc
      _ ≤ A*x^g*(c/A*x^(1-g)) := mul_le_mul_of_nonneg_left logBound (by positivity)
      _ = c*(x^g*x^(1-g)) := by field_simp
      _ = _ := by rw [← Real.rpow_add px]; simp
  obtain ⟨fin,lower,⟨bad,upper⟩,_⟩ := est x hx
  let pool := fin.toFinset
  have comp : bad.toFinset = pool.filter (fun I ↦ ¬ I.absNorm.Prime) := by ext; simp [pool]
  rw [Set.ncard_eq_toFinset_card _ bad,comp] at upper
  rw [Set.ncard_eq_toFinset_card _ fin] at lower
  have split : ((degreeOnePrimes K x).card:ℝ) + ((pool.filter (fun I ↦ ¬ I.absNorm.Prime)).card:ℝ) = pool.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := pool) (p := fun I ↦ I.absNorm.Prime)
  have total := main.trans lower
  change A*x^g ≤ (pool.card:ℝ) at total
  have high : C*Real.sqrt x ≤ max 0 C*x^g := by
    rw [Real.sqrt_eq_rpow]
    exact mul_le_mul (le_max_right ..) (Real.rpow_le_rpow_of_exponent_le big.le (le_max_right ..))
      (Real.rpow_nonneg px.le _) (le_max_left ..)
  have first : D*x^e ≤ max 0 D*x^g := mul_le_mul (le_max_right ..)
    (Real.rpow_le_rpow_of_exponent_le big.le (le_max_left ..)) (Real.rpow_nonneg px.le _) (le_max_left ..)
  dsimp only [A] at total
  linarith only [total,split,upper.trans high,first,Real.rpow_nonneg px.le g]

private theorem degreeOnePrimes_unbounded (primes : Claim.primeIdealEstimates) (D : ℝ) :
    ∀ᶠ x : ℝ in atTop, D < ((degreeOnePrimes K x).card : ℝ) := by
  filter_upwards [degreeOnePrimes_powerLower K primes (by norm_num : (0:ℝ)<1) (D+1)] with x hx
  rw [Real.rpow_zero,mul_one] at hx
  linarith

/-- The norm of the product of distinct maximal ideals dividing a nonzero
certificate is bounded by the norm of its principal ideal. -/
theorem certificate_primeNormProduct (T : Finset (Ideal (Integers K)))
    (hp : ∀ I ∈ T, I.IsMaximal) (a : Integers K) (ha : a ≠ 0) (haT : ∀ I ∈ T, a ∈ I) :
    (∏ I ∈ T, I.absNorm) ≤ (Ideal.span {a}).absNorm := by
  let J : Ideal (Integers K) := Ideal.span {a}
  have hJ : J ≤ ∏ I ∈ T, I := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (J := fun I ↦ I) (s := T) (by
      intro I hI I' hI' hne
      exact Ideal.isCoprime_iff_sup_eq.mpr ((hp I hI).coprime_of_ne (hp I' hI') hne))]
    exact le_iInf (fun I ↦ le_iInf (fun hI ↦ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (haT I hI))))
  have hpos : 0 < J.absNorm := Ideal.absNorm_pos_of_nonZeroDivisors
    ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [J] using ha)⟩
  change _ ≤ J.absNorm
  simpa only [map_prod] using Nat.le_of_dvd hpos (Ideal.absNorm_dvd_absNorm_of_le hJ)

theorem certificate_product_bound {X : ℝ} (hX : 0 ≤ X) (T : Finset (Ideal (Integers K)))
    (hT : ∀ I ∈ T, I ∈ primeDyad K X) (a : Integers K) (ha : a ≠ 0) (haT : ∀ I ∈ T, a ∈ I) :
    X^T.card ≤ ((Ideal.span {a}).absNorm : ℝ) := by
  calc
    X^T.card = ∏ _I ∈ T, X := by simp
    _ ≤ ∏ I ∈ T, (I.absNorm : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ hX)
      (fun I hI ↦ (hT I hI).2.2.1)
    _ ≤ _ := by
      exact_mod_cast (certificate_primeNormProduct K T
        (fun I hI ↦ (hT I hI).2.1.isMaximal (hT I hI).1) a ha haT)

/-- The degree-one prime in GOOD avoids every certificate simultaneously.
The threshold in B depends only on the field and the fixed exponents. -/
theorem exists_good_prime (primes : Claim.primeIdealEstimates) (A η : ℝ)
    (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (S : Finset (Integers K)) (X : ℝ), S.card ≤ A → B^η ≤ X →
      (∀ a ∈ S, a ≠ 0 ∧ |(Algebra.norm ℚ (a:K) : ℚ)| ≤ B^A) →
      ∃ I ∈ primeDyad K X, I.absNorm.Prime ∧ ∀ a ∈ S, a ∉ I := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (degreeOnePrimes_unbounded K primes (A*A/η))
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hη).eventually_ge_atTop X₀ |>.and (eventually_gt_atTop (1:ℝ)))
  refine ⟨B₀, ?_⟩
  intro B hB S X hS hX hval
  obtain ⟨hBX, hB1⟩ := hB₀ B hB
  let T := degreeOnePrimes K X
  have hT (I) (hI : I ∈ T) : I ∈ primeDyad K X ∧ I.absNorm.Prime := by
    simpa [T, degreeOnePrimes] using hI
  by_contra! hbad
  let a := ∏ u ∈ S, u
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun u hu ↦ (hval u hu).1)
  have haT (I) (hI : I ∈ T) : a ∈ I := by
    have hp := hT I hI
    exact (hp.1.2.1.prod_mem_iff_exists_mem S).mpr (hbad I hp.1 hp.2)
  have hBpos := zero_lt_one.trans hB1
  have hbound := certificate_product_bound K
    (le_trans (Real.rpow_nonneg hBpos.le _) hX) T (fun I hI ↦ (hT I hI).1) a ha haT
  have haN : ((Ideal.span {a}).absNorm : ℝ) ≤ (B^A)^S.card := calc
    _ = ∏ u ∈ S, ((Ideal.span {u}).absNorm : ℝ) := by
      rw [show Ideal.span {a} = ∏ u ∈ S, Ideal.span {u} from (Ideal.prod_span_singleton S _).symm,
        map_prod, Nat.cast_prod]
    _ ≤ ∏ _u ∈ S, B^A := Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
      (fun u hu ↦ (absNorm_span_eq_abs_fieldNorm u).symm ▸ (hval u hu).2)
    _ = _ := by simp
  have h := (pow_le_pow_left₀ (Real.rpow_nonneg hBpos.le _) hX T.card).trans (hbound.trans haN)
  rw [← Real.rpow_mul_natCast hBpos.le, ← Real.rpow_mul_natCast hBpos.le,
    Real.rpow_le_rpow_left_iff hB1] at h
  have hlarge : A*A/η < T.card := hX₀ X (hBX.trans hX)
  have hsmall := h.trans (mul_le_mul_of_nonneg_left hS (zero_le_one.trans hA))
  exact (not_lt_of_ge (by simpa [mul_comm] using hsmall)) ((div_lt_iff₀ hη).mp hlarge)

end DimensionGrowth
