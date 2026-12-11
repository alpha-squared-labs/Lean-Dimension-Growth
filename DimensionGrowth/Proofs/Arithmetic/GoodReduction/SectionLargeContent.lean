/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionPrimeBoxes
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! The large-content alternative in the finite-place part of the short-section counts for cubic
fivefolds and sixfolds. A prime larger than J^(1/4) is treated in the original boxes. Otherwise a
divisor in [J^(3/4),J] can be used in the simultaneous three-column density. -/

public noncomputable section
open NumberField UniqueFactorizationMonoid
namespace DimensionGrowth

private theorem subproduct_normRange {K : Type} [Field K] [NumberField K]
    (s : Multiset (Ideal (𝓞 K))) {A b : ℝ} (hb : 1 ≤ b)
    (small : ∀ p ∈ s, (p.absNorm:ℝ) ≤ b) (large : A ≤ (s.prod.absNorm:ℝ)) (hA : 1 ≤ A) :
    ∃ t ≤ s, A ≤ (t.prod.absNorm:ℝ) ∧ (t.prod.absNorm:ℝ) ≤ A*b := by
  induction s using Multiset.induction_on with
  | empty =>
    exact ⟨0, le_rfl, large, by simpa using one_le_mul_of_one_le_of_one_le hA hb⟩
  | cons p s ih =>
    by_cases enough : A ≤ (s.prod.absNorm:ℝ)
    · obtain ⟨t, sub, lo, hi⟩ := ih (fun q hq ↦ small q (Multiset.mem_cons_of_mem hq)) enough
      exact ⟨t, sub.trans (Multiset.le_cons_self ..), lo, hi⟩
    · refine ⟨p ::ₘ s, le_rfl, large, ?_⟩
      rw [Multiset.prod_cons, map_mul, Nat.cast_mul, mul_comm]
      exact mul_le_mul (le_of_not_ge enough) (small p (Multiset.mem_cons_self ..)) (Nat.cast_nonneg _)
        (zero_le_one.trans hA)

/-- Prime factors are taken with their full multiplicities, so the divisor
alternative applies to powers of a single small prime as well. -/
theorem sectionContent_divisorRange {K : Type} [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) {J : ℝ} (hJ : 1 ≤ J) (large : J < I.absNorm) :
    (∃ p ∈ normalizedFactors I, J^(1/4:ℝ) ≤ p.absNorm) ∨
    (∃ U : Ideal (𝓞 K), U ∣ I ∧ J^(3/4:ℝ) ≤ U.absNorm ∧ (U.absNorm:ℝ) ≤ J) := by
  classical
  by_cases big : ∃ p ∈ normalizedFactors I, J^(1/4:ℝ) ≤ p.absNorm
  · exact Or.inl big
  push Not at big
  have pos := zero_lt_one.trans_le hJ
  have budget : J^(3/4:ℝ)*J^(1/4:ℝ) = J := by rw [← Real.rpow_add pos]; norm_num
  have lower : J^(3/4:ℝ) ≤ J := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hJ (by norm_num : (3/4:ℝ) ≤ 1)
  obtain ⟨t, sub, lo, hi⟩ := subproduct_normRange (normalizedFactors I)
    (Real.one_le_rpow hJ (by norm_num : (0:ℝ) ≤ 1/4)) (fun p hp ↦ (big p hp).le)
    (by rw [Ideal.prod_normalizedFactors_eq_self hI]; exact lower.trans large.le)
    (Real.one_le_rpow hJ (by norm_num : (0:ℝ) ≤ 3/4))
  exact Or.inr ⟨t.prod, (Ideal.prod_normalizedFactors_eq_self hI) ▸ Multiset.prod_dvd_prod_of_le sub,
    lo, hi.trans_eq budget⟩

/-- For a fixed ideal of norm greater than J the cost of three columns
in their original boxes is O((N gridContent)^3 J^(-3/4+η)) of their volume.
No assumption relating the prime factors of I to the largest width is needed. -/
theorem sectionCubic_threeColumnLargeContent (K : Type) [Field K] [NumberField K]
    (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ (1:ℝ), ∀ Q : Poly (𝓞 K) (n+1), Q.IsHomogeneous 3 → sectionGridContent Q ≠ ⊥ →
      ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∀ (J : ℝ) (L : Fin 3 → ℝ), 1 ≤ J → J < I.absNorm →
        (∀ i, J ≤ L i) →
        CardBound {x : Fin 3 → Vec (𝓞 K) (n+1) | ∀ i, x i ∈ sectionCongruenceColumn Q I (L i)}
          (C*((sectionGridContent Q).absNorm:ℝ)^3*(∏ i, L i)^(n+1)*J^(-3/4+η)) := by
  classical
  obtain ⟨P, hP, primeBox⟩ := sectionCubic_primeColumnBox K n
  obtain ⟨D, hD, idealBox⟩ := sectionCubic_threeColumnIdeal K n hη
  let C := max (P^3) D
  have hC : 1 ≤ C := hD.trans (le_max_right ..)
  refine ⟨C, hC, ?_⟩
  intro Q hom nz I hI J L hJ large wide
  let N : ℝ := (sectionGridContent Q).absNorm
  let V := (∏ i, L i)^(n+1)
  let T (I : Ideal (𝓞 K)) := {x : Fin 3 → Vec (𝓞 K) (n+1) | ∀ i, x i ∈ sectionCongruenceColumn Q I (L i)}
  have Jpos := zero_lt_one.trans_le hJ
  have lp (i) := Jpos.trans_le (wide i)
  have nn : 1 ≤ N := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp nz))
  have vpos : 0 ≤ V := pow_nonneg (Finset.prod_nonneg (fun i _ ↦ (lp i).le)) _
  have mono {U : Ideal (𝓞 K)} (le : I ≤ U) : T I ⊆ T U :=
    fun x hx i ↦ ⟨(hx i).1, le (hx i).2⟩
  change CardBound (T I) (C*N^3*V*J^(-3/4+η))
  rcases sectionContent_divisorRange I hI hJ large with ⟨p, hp, big⟩ | ⟨U, divides, lower, upper⟩
  · have factor := prime_of_normalized_factor p hp
    have below := ((Ideal.mem_normalizedFactors_iff hI).mp hp).2
    let E := J^(1/4:ℝ)
    have epos : 0 < E := Real.rpow_pos_of_pos Jpos _
    have eSmall : E ≤ J := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hJ (by norm_num : (1/4:ℝ) ≤ 1)
    have side (i) : CardBound (sectionCongruenceColumn Q p (L i)) (P*N*(L i)^(n+1)/E) := by
      apply (primeBox Q hom nz p (Ideal.isPrime_of_prime factor) factor.ne_zero _ (hJ.trans (wide i))).weaken
      have w : max 1 (L i/p.absNorm) ≤ L i/E :=
        max_le ((one_le_div epos).mpr (eSmall.trans (wide i))) (div_le_div_of_nonneg_left (lp i).le epos big)
      calc
        _ ≤ (P*N*(L i)^n)*(L i/E) := mul_le_mul_of_nonneg_left w
          (mul_nonneg (mul_nonneg (zero_le_one.trans hP) (zero_le_one.trans nn)) (pow_nonneg (lp i).le n))
        _ = _ := by rw [pow_succ]; ring
    have exponent : (E^3)⁻¹ = J^(-3/4:ℝ) := by
      rw [show E^3 = J^(3/4:ℝ) by rw [← Real.rpow_mul_natCast Jpos.le]; norm_num,
        show (-3/4:ℝ) = -(3/4) by ring, Real.rpow_neg Jpos.le]
    apply ((CardBound.pi side).subset (mono below)).weaken
    calc
      _ = (P^3)*N^3*V*(E^3)⁻¹ := by
        simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow, Fin.prod_const, V]
        ring
      _ ≤ C*N^3*V*J^(-3/4+η) := by
        rw [exponent]
        have coeff := mul_le_mul_of_nonneg_right (le_max_left (P^3) D) (pow_nonneg (zero_le_one.trans nn) 3)
        exact mul_le_mul (mul_le_mul_of_nonneg_right coeff vpos)
          (Real.rpow_le_rpow_of_exponent_le hJ (by linarith)) (Real.rpow_nonneg Jpos.le _)
          (mul_nonneg (mul_nonneg (zero_le_one.trans hC) (pow_nonneg (zero_le_one.trans nn) _)) vpos)
  · have nu : U ≠ ⊥ := by rintro rfl; exact hI (zero_dvd_iff.mp divides)
    have pos : 0 < (U.absNorm:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp nu))
    have cost : (U.absNorm:ℝ)^(η-1) ≤ J^(-3/4+η) := by
      rw [Real.rpow_sub pos, Real.rpow_one, add_comm, Real.rpow_add Jpos,
        show (-3/4:ℝ) = -(3/4) by ring, Real.rpow_neg Jpos.le, ← div_eq_mul_inv]
      exact div_le_div₀ (Real.rpow_nonneg Jpos.le _) (Real.rpow_le_rpow pos.le upper hη.le)
        (Real.rpow_pos_of_pos Jpos _) lower
    apply ((idealBox Q hom nz U nu L (fun i ↦ upper.trans (wide i))).subset (mono (Ideal.dvd_iff_le.mp divides))).weaken
    have coeff : D*N ≤ C*N^3 := mul_le_mul (le_max_right ..) (le_self_pow₀ nn (by decide))
      (zero_le_one.trans nn) (zero_le_one.trans hC)
    exact mul_le_mul (mul_le_mul_of_nonneg_right coeff vpos) cost (Real.rpow_nonneg pos.le _)
      (mul_nonneg (mul_nonneg (zero_le_one.trans hC) (pow_nonneg (zero_le_one.trans nn) _)) vpos)

end DimensionGrowth
