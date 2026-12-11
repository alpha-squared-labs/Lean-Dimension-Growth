/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The ideal-divisor estimate of the height and projection reductions, uniform over number fields
of bounded degree. -/

public noncomputable section
open NumberField UniqueFactorizationMonoid Filter
open scoped BigOperators

namespace DimensionGrowth

private theorem factorNorm_two_le {K : Type} [Field K] [NumberField K]
    {I P : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hP : P ∈ normalizedFactors I) : 2 ≤ P.absNorm := by
  have h0 := mt Ideal.absNorm_eq_zero_iff.mp (ne_zero_of_mem_normalizedFactors hP)
  have h1 := mt Ideal.absNorm_eq_one_iff.mp ((Ideal.mem_normalizedFactors_iff hI).mp hP).1.ne_top
  omega

/-- Small prime ideals in a factorization also occur in the factorization of
the rational factorial. Its norm bounds even their number with multiplicity. -/
private theorem smallIdealFactors_card {K : Type} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (L : ℕ) :
    ((normalizedFactors I).toFinset.filter (fun P ↦ P.absNorm < L)).card ≤
      L.factorial ^ Module.finrank ℚ K := by
  classical
  let J : Ideal (𝓞 K) := Ideal.span {(L.factorial : 𝓞 K)}
  have hJ : J ≠ ⊥ := by simp [J, Nat.factorial_ne_zero]
  have sub : (normalizedFactors I).toFinset.filter (fun P ↦ P.absNorm < L) ⊆
      (normalizedFactors J).toFinset := by
    intro P hp
    obtain ⟨hp, hL⟩ := Finset.mem_filter.mp hp
    have hP := Multiset.mem_toFinset.mp hp
    have hd := Nat.dvd_factorial (by have := factorNorm_two_le hI hP; omega : 0 < P.absNorm) hL.le
    apply Multiset.mem_toFinset.mpr
    refine (Ideal.mem_normalizedFactors_iff hJ).mpr ⟨((Ideal.mem_normalizedFactors_iff hI).mp hP).1, ?_⟩
    apply P.span_singleton_le_iff_mem.mpr
    obtain ⟨m, hm⟩ := hd
    rw [hm, Nat.cast_mul]
    exact P.mul_mem_right _ P.absNorm_mem
  have lower (s : Multiset (Ideal (𝓞 K))) (hs : ∀ P ∈ s, 2 ≤ P.absNorm) :
      2 ^ s.card ≤ s.prod.absNorm := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons P s ih =>
      rw [Multiset.card_cons, pow_succ, Multiset.prod_cons, map_mul, mul_comm P.absNorm]
      exact Nat.mul_le_mul (ih (fun Q hQ ↦ hs Q (Multiset.mem_cons_of_mem hQ)))
        (hs P (Multiset.mem_cons_self ..))
  calc
    _ ≤ (normalizedFactors J).card := (Finset.card_le_card sub).trans (Multiset.toFinset_card_le _)
    _ ≤ 2 ^ (normalizedFactors J).card := Nat.lt_two_pow_self.le
    _ ≤ _ := by simpa only [Ideal.prod_normalizedFactors_eq_self hJ, J, Ideal.absNorm_span_natCast,
      RingOfIntegers.rank] using lower (normalizedFactors J) (fun _ h ↦ factorNorm_two_le hJ h)

private theorem divisorMultiplicity_bound {ε : ℝ} (hε : 0 < ε) {L : ℕ}
    (hL : ∀ m : ℕ, L ≤ m → 2 ≤ (m : ℝ) ^ ε) (m e : ℕ) (hm : 2 ≤ m) :
    (e + 1 : ℝ) ≤ (if m < L then 2^ε / (2^ε-1) else 1) * ((m : ℝ)^ε)^e := by
  let b : ℝ := 2^ε
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) hε
  split_ifs with h
  · have he := one_add_mul_le_pow (a := b-1) (by linarith : -2 ≤ b-1) e
    rw [add_sub_cancel] at he
    have hp : 1 ≤ b^e := one_le_pow₀ hb.le
    have hmul : (e+1 : ℝ)*(b-1) ≤ b*b^e := by nlinarith
    calc
      _ ≤ b/(b-1)*b^e := by
        simpa only [div_mul_eq_mul_div] using (le_div_iff₀ (sub_pos.mpr hb)).mpr hmul
      _ ≤ _ := by
        gcongr
        exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hm) hε.le
  · rw [one_mul]
    have he : e+1 ≤ 2^e := Nat.lt_two_pow_self
    exact (by exact_mod_cast he : (e+1 : ℝ) ≤ (2:ℝ)^e).trans
      (pow_le_pow_left₀ (by norm_num) (hL m (by omega)) _)

/-- For every nonzero integral ideal I of any field of degree at most D, the
number of its integral ideal divisors is at most C(D,ε) N(I)^ε. -/
theorem idealDivisors_bound (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
      ∀ I : Ideal (𝓞 K), I ≠ ⊥ → CardBound {J : Ideal (𝓞 K) | J ∣ I} (C*(I.absNorm : ℝ)^ε) := by
  classical
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 : ℝ)))
  let A : ℝ := 2^ε/(2^ε-1)
  have hb : 1 < (2:ℝ)^ε := Real.one_lt_rpow (by norm_num) hε
  have hA : 1 ≤ A := (le_div_iff₀ (sub_pos.mpr hb)).mpr (by linarith)
  refine ⟨A^(L.factorial^D), pow_pos (zero_lt_one.trans_le hA) _, ?_⟩
  intro K _ _ hD I hI
  let s := normalizedFactors I
  let T := s.toFinset.pi fun P ↦ Finset.range (s.count P+1)
  let code (J : Ideal (𝓞 K)) := fun P (_ : P ∈ s.toFinset) ↦ (normalizedFactors J).count P
  have hJ {J : Ideal (𝓞 K)} (hd : J ∣ I) : J ≠ 0 := fun hj ↦ hI (zero_dvd_iff.mp (hj ▸ hd))
  have hsub {J : Ideal (𝓞 K)} (hd : J ∣ I) : normalizedFactors J ≤ s :=
    (dvd_iff_normalizedFactors_le_normalizedFactors (hJ hd) hI).mp hd
  have maps : Set.MapsTo code {J : Ideal (𝓞 K) | J ∣ I} T := fun J h ↦
    Finset.mem_pi.mpr (fun P _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Multiset.le_iff_count.mp (hsub h) P)))
  have hinj : Set.InjOn code {J : Ideal (𝓞 K) | J ∣ I} := by
    intro J hJ' J' hJ'' h
    rw [← Ideal.prod_normalizedFactors_eq_self (hJ hJ'), ← Ideal.prod_normalizedFactors_eq_self (hJ hJ'')]
    congr 1
    ext P
    by_cases hP : P ∈ s.toFinset
    · exact congrFun (congrFun h P) hP
    · have hout : P ∉ s := fun hp ↦ hP (Multiset.mem_toFinset.mpr hp)
      rw [Multiset.count_eq_zero.mpr (fun hp ↦ hout (Multiset.mem_of_le (hsub hJ') hp)),
        Multiset.count_eq_zero.mpr (fun hp ↦ hout (Multiset.mem_of_le (hsub hJ'') hp))]
  refine ⟨Set.Finite.of_injOn maps hinj T.finite_toSet, ?_⟩
  have hc := Set.ncard_le_ncard_of_injOn code maps hinj T.finite_toSet
  rw [Set.ncard_coe_finset, show T.card = ∏ P ∈ s.toFinset, (s.count P+1) by
    simp [T, Finset.card_pi]] at hc
  have hnorm : ∏ P ∈ s.toFinset, ((P.absNorm : ℝ)^ε)^s.count P = (I.absNorm : ℝ)^ε := by
    simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm ε,
      Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    rw [Real.finsetProd_rpow _ _ (fun P _ ↦ by positivity)]
    congr 1
    exact_mod_cast (show ∏ P ∈ s.toFinset, P.absNorm ^ s.count P = I.absNorm by
      rw [← Finset.prod_multiset_map_count, ← map_multiset_prod, Ideal.prod_normalizedFactors_eq_self hI])
  have hsmall := (smallIdealFactors_card hI L).trans (Nat.pow_le_pow_right (Nat.factorial_pos L) hD)
  have hweight : ∏ P ∈ s.toFinset, (if P.absNorm < L then A else 1) ≤ A^(L.factorial^D) := by
    rw [← Finset.prod_filter, Finset.prod_const]
    exact pow_le_pow_right₀ hA hsmall
  calc
    _ ≤ ∏ P ∈ s.toFinset, (s.count P+1 : ℝ) := by exact_mod_cast hc
    _ ≤ ∏ P ∈ s.toFinset, (if P.absNorm < L then A else 1)*((P.absNorm : ℝ)^ε)^s.count P :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun P hP ↦
        divisorMultiplicity_bound hε hL P.absNorm _ (factorNorm_two_le hI (Multiset.mem_toFinset.mp hP)))
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, hnorm]
      exact mul_le_mul_of_nonneg_right hweight (by positivity)

end DimensionGrowth
