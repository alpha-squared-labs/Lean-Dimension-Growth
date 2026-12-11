/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Sources
import TauCeti.NumberTheory.RamificationInertia.Tower
import Mathlib.RingTheory.Ideal.Int
import Mathlib.Data.Set.Card.Arithmetic

/-! Counts of nonzero prime ideals of an arbitrary number field in the original norm interval. -/

public noncomputable section
open NumberField Filter Asymptotics
open scoped BigOperators Topology

namespace DimensionGrowth

variable (K : Type) [Field K] [NumberField K]

/-- Nonzero prime ideals of norm at most a real cutoff, including its endpoint. -/
@[expose] def primesUpTo (x : ℝ) : Set (Ideal (RingOfIntegers K)) :=
  {I | I ≠ ⊥ ∧ I.IsPrime ∧ (I.absNorm : ℝ) ≤ x}

theorem primesUpTo_finite (x : ℝ) : (primesUpTo K x).Finite := by
  refine (Ring.HasFiniteQuotients.finite_absNorm_le (S := RingOfIntegers K) ⌈x⌉₊).subset ?_
  intro I hI
  exact_mod_cast hI.2.2.trans (Nat.le_ceil x)

theorem primeDyad_finite (x : ℝ) : (primeDyad K x).Finite :=
  (primesUpTo_finite K (2*x)).subset (fun _ h ↦ ⟨h.1, h.2.1, h.2.2.2⟩)

/-- Each rational prime has at most the integral rank many prime ideals above it,
even when the finite set omits some primes above the rational prime. -/
theorem primeIdeal_fiber_card (S : Finset (Ideal (RingOfIntegers K)))
    (prime : ∀ I ∈ S, I.IsPrime) (p : ℕ) :
    (S.filter (fun I ↦ (I.under ℤ).absNorm = p)).card ≤ Module.finrank ℤ (RingOfIntegers K) := by
  classical
  let J : Ideal ℤ := Ideal.span {(p : ℤ)}
  let F := S.filter (fun I ↦ (I.under ℤ).absNorm = p)
  have hsub : (F : Set _) ⊆ J.primesOver (RingOfIntegers K) := by
    intro I hI
    obtain ⟨hIS, heq⟩ := Finset.mem_filter.mp hI
    refine ⟨prime I hIS, ⟨?_⟩⟩
    change Ideal.span {(p : ℤ)} = I.under ℤ
    rw [← heq, Int.ideal_span_absNorm_eq_self]
  rcases F.eq_empty_or_nonempty with h | ⟨I, hI⟩
  · change F.card ≤ _
    simp [h]
  have : J.IsPrime := (hsub hI).2.over.symm ▸ (hsub hI).1.under ℤ
  have hfinite := Algebra.QuasiFinite.finite_primesOver (S := RingOfIntegers K) J
  simpa only [Set.ncard_coe_finset] using
    (Set.ncard_le_ncard hsub hfinite).trans
      (TauCeti.RamificationInertia.ncard_primesOver_le_finrank (S := RingOfIntegers K) J)

/-- A nonprime absolute norm is at least the square of its rational prime below.
Each rational prime contributes at most the integral rank of the field. -/
theorem primeDyad_nonprime_norm (x : ℝ) :
    CardBound {I ∈ primeDyad K x | ¬ Nat.Prime I.absNorm}
      (Module.finrank ℤ (RingOfIntegers K) * Real.sqrt (2*x)) := by
  classical
  let S := {I ∈ primeDyad K x | ¬ Nat.Prime I.absNorm}
  have hS : S.Finite := (primeDyad_finite K x).subset fun _ h ↦ h.1
  let rationalPrime := fun I : Ideal (RingOfIntegers K) ↦ (I.under ℤ).absNorm
  let T := Finset.Icc 1 ⌊Real.sqrt (2*x)⌋₊
  have hmap (I) (hI : I ∈ hS.toFinset) : rationalPrime I ∈ T := by
    obtain ⟨⟨hne, hp, _, hupper⟩, hbad⟩ := hS.mem_toFinset.mp hI
    have : I.IsPrime := hp
    have : NeZero I := ⟨hne⟩
    have hp' : (rationalPrime I).Prime := Nat.absNorm_under_prime I
    have hpow : rationalPrime I ^ I.inertiaDeg ℤ = I.absNorm :=
      Ideal.absNorm_pow_inertiaDeg (I.under ℤ) I
    have hf : 2 ≤ I.inertiaDeg ℤ := by
      have hpos := I.inertiaDeg_pos ℤ
      by_contra! h
      have hone : I.inertiaDeg ℤ = 1 := by omega
      rw [hone, pow_one] at hpow
      exact hbad (hpow ▸ hp')
    have hsq : rationalPrime I ^ 2 ≤ I.absNorm :=
      hpow ▸ Nat.pow_le_pow_right hp'.pos hf
    have hreal : (rationalPrime I : ℝ)^2 ≤ 2*x :=
      le_trans (by exact_mod_cast hsq) hupper
    exact Finset.mem_Icc.mpr ⟨hp'.one_lt.le, Nat.le_floor
      ((Real.le_sqrt (by positivity) (le_trans (sq_nonneg _) hreal)).mpr hreal)⟩
  have hfiber (p : ℕ) := primeIdeal_fiber_card K hS.toFinset
    (fun I hI ↦ (hS.mem_toFinset.mp hI).1.2.1) p
  have hcard : hS.toFinset.card ≤ T.card * Module.finrank ℤ (RingOfIntegers K) := by
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    simpa using Finset.sum_le_sum (s := T) (fun p _ ↦ hfiber p)
  refine ⟨hS, ?_⟩
  calc (S.ncard : ℝ) ≤ (T.card : ℝ) * Module.finrank ℤ (RingOfIntegers K) := by
        rw [Set.ncard_eq_toFinset_card S hS]
        exact_mod_cast hcard
    _ ≤ Module.finrank ℤ (RingOfIntegers K) * Real.sqrt (2*x) := by
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        simpa [T, Nat.card_Icc] using Nat.floor_le (Real.sqrt_nonneg (2*x))

private theorem primesUpTo_double (x : ℝ) :
    (primesUpTo K (2*x)).ncard ≤ (primesUpTo K x).ncard + (primeDyad K x).ncard := by
  have h : primesUpTo K (2*x) ⊆ primesUpTo K x ∪ primeDyad K x := by
    intro I hI
    by_cases hIx : (I.absNorm : ℝ) ≤ x
    · exact Or.inl ⟨hI.1, hI.2.1, hIx⟩
    · exact Or.inr ⟨hI.1, hI.2.1, le_of_not_ge hIx, hI.2.2⟩
  exact (Set.ncard_le_ncard h ((primesUpTo_finite K x).union (primeDyad_finite K x))).trans
    (Set.ncard_union_le _ _)

/-- The prime ideal theorem gives a lower bound on the closed dyadic interval.
Using cumulative counts only discards the possible primes of norm exactly `x`. -/
theorem primeDyad_eventually_lower
    (hπ : (fun x : ℝ ↦ ((primesUpTo K x).ncard : ℝ)) ~[atTop] (fun x ↦ x / Real.log x)) :
    ∀ᶠ x : ℝ in atTop, (1/8 : ℝ) * x / Real.log x ≤ (primeDyad K x).ncard := by
  let π := fun x : ℝ ↦ ((primesUpTo K x).ncard : ℝ)
  have hnear : ∀ᶠ y : ℝ in atTop,
      (15/16 : ℝ)*y ≤ π y * Real.log y ∧ π y * Real.log y ≤ (17/16 : ℝ)*y := by
    filter_upwards [hπ.isLittleO.def (by norm_num : 0 < (1/16 : ℝ)), eventually_gt_atTop (1:ℝ)]
      with y h hy
    have hl := Real.log_pos hy
    change ‖π y - y / Real.log y‖ ≤ (1/16 : ℝ) * ‖y / Real.log y‖ at h
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg (by linarith) hl.le), abs_le] at h
    constructor
    · have hh := mul_le_mul_of_nonneg_right h.1 hl.le
      field_simp [hl.ne'] at hh
      linarith
    · have hh := mul_le_mul_of_nonneg_right h.2 hl.le
      field_simp [hl.ne'] at hh
      linarith
  have hd : Tendsto (fun x : ℝ ↦ 2*x) atTop atTop := tendsto_id.const_mul_atTop zero_lt_two
  filter_upwards [hnear, hd.eventually hnear, eventually_ge_atTop (4:ℝ)] with x hx h2x hx4
  have lx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog : Real.log (2*x) ≤ (3/2 : ℝ)*Real.log x := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^2) (by linarith : (2:ℝ)^2 ≤ x)
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have hscale := mul_le_mul_of_nonneg_left hlog (show 0 ≤ π (2*x) by dsimp [π]; positivity)
  have hdiff : π (2*x) - π x ≤ ((primeDyad K x).ncard : ℝ) := by
    apply sub_le_iff_le_add'.mpr
    dsimp only [π]
    exact_mod_cast primesUpTo_double K x
  apply (div_le_iff₀ lx).mpr
  nlinarith only [hscale, h2x.1, hx.2, mul_le_mul_of_nonneg_right hdiff lx.le, hx4]

/-- The analytic inputs use cumulative prime counts and the logarithmically weighted sum. -/
def primeIdealAsymptotics : Prop :=
  ((fun x : ℝ ↦ ((primesUpTo K x).ncard : ℝ)) ~[atTop] (fun x ↦ x / Real.log x)) ∧
    ((fun x : ℝ ↦ (∑ᶠ I ∈ primesUpTo K x, Real.log I.absNorm / I.absNorm) - Real.log x)
      =O[atTop] (fun _ ↦ (1 : ℝ)))

/-- Transfer the prime ideal theorem and first Mertens estimate from any
height-one-spectrum enumeration with TauCeti's inclusive norm convention. -/
theorem primeIdealAsymptotics_of_spectrum
    (P : ℝ → Finset (IsDedekindDomain.HeightOneSpectrum (RingOfIntegers K)))
    (hP : ∀ x p, p ∈ P x ↔ (p.asIdeal.absNorm : ℝ) ≤ x)
    (hπ : (fun x ↦ ((P x).card : ℝ)) ~[atTop] (fun x ↦ x / Real.log x))
    (hM : (fun x ↦ (∑ p ∈ P x, Real.log p.asIdeal.absNorm / p.asIdeal.absNorm) - Real.log x)
      =O[atTop] (fun _ ↦ (1 : ℝ))) : primeIdealAsymptotics K := by
  classical
  let forget : IsDedekindDomain.HeightOneSpectrum (RingOfIntegers K) ↪ Ideal (RingOfIntegers K) :=
    ⟨_, IsDedekindDomain.HeightOneSpectrum.asIdeal_injective⟩
  have map_primes (x : ℝ) : (P x).map forget = (primesUpTo_finite K x).toFinset := by
    ext I
    rw [Finset.mem_map, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.ne_bot, p.isPrime, (hP x p).mp hp⟩
    · rintro ⟨hne, hp, hnorm⟩
      let p : IsDedekindDomain.HeightOneSpectrum (RingOfIntegers K) := ⟨I, hp, hne⟩
      exact ⟨p, (hP x p).mpr hnorm, rfl⟩
  constructor
  · have h (x : ℝ) : (primesUpTo K x).ncard = (P x).card := by
      rw [Set.ncard_eq_toFinset_card _ (primesUpTo_finite K x), ← map_primes, Finset.card_map]
    simpa only [h] using hπ
  · have h (x : ℝ) : (∑ᶠ I ∈ primesUpTo K x, Real.log I.absNorm / I.absNorm) =
        ∑ p ∈ P x, Real.log p.asIdeal.absNorm / p.asIdeal.absNorm := by
      rw [finsum_mem_eq_finite_toFinset_sum _ (primesUpTo_finite K x), ← map_primes,
        Finset.sum_map]
      rfl
    simpa only [h] using hM

theorem primeIdealEstimates_of_asymptotics
    (analytic : ∀ (K : Type) [Field K] [NumberField K], primeIdealAsymptotics K) :
    Claim.primeIdealEstimates := by
  intro K _ _
  obtain ⟨hπ, hM⟩ := analytic K
  obtain ⟨A, hA⟩ := hM.isBigOWith
  let c := (Module.finrank ℤ (RingOfIntegers K) : ℝ) * Real.sqrt 2
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp ((primeDyad_eventually_lower K hπ).and hA.bound)
  refine ⟨1/8, max c A, x₀, by norm_num, ?_⟩
  intro x hx
  obtain ⟨hlower, hmertens⟩ := hx₀ x hx
  obtain ⟨hfin, hbad⟩ := primeDyad_nonprime_norm K x
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), ← mul_assoc] at hbad
  rw [Real.norm_eq_abs, norm_one, mul_one] at hmertens
  exact ⟨primeDyad_finite K x, hlower, ⟨hfin, hbad.trans
    (mul_le_mul_of_nonneg_right (le_max_left c A) (Real.sqrt_nonneg x))⟩,
    hmertens.trans (le_max_right c A)⟩

end DimensionGrowth
