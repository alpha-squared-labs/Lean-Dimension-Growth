/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionResidueColumns
import DimensionGrowth.Proofs.Arithmetic.Divisibility.IdealDivisors
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The three remaining columns in the short-section counts for cubic fivefolds and sixfolds are
counted at the same ideal. The Chinese remainder theorem combines their local densities even when
the chosen direction is different at every prime. -/

public noncomputable section
open MvPolynomial NumberField UniqueFactorizationMonoid Filter
namespace DimensionGrowth

/-- The exact number of solution vectors modulo an ideal is multiplicative
over its distinct prime-power factors, for every polynomial. -/
theorem sectionResidueZeros_crt {R : Type} [CommRing R] [IsDedekindDomain R] {n : ℕ}
    (Q : Poly R n) (I : Ideal R) (hI : I ≠ ⊥) :
    (sectionResidueZeros Q I).ncard = ∏ p ∈ (normalizedFactors I).toFinset,
      (sectionResidueZeros Q (p^((normalizedFactors I).count p))).ncard := by
  classical
  let T := (factors I).toFinset
  let J (p : T) := p.val^((factors I).count p.val)
  let crt := IsDedekindDomain.quotientEquivPiFactors hI
  let project (p : T) := (Pi.evalRingHom (fun p : T ↦ R ⧸ J p) p).comp crt.toRingHom
  have compatible (p : T) : (project p).comp (Ideal.Quotient.mk I) = Ideal.Quotient.mk (J p) := rfl
  have value (p : T) (x : Vec (R ⧸ I) n) :
      eval (project p ∘ x) (MvPolynomial.map (Ideal.Quotient.mk (J p)) Q) =
        project p (eval x (MvPolynomial.map (Ideal.Quotient.mk I) Q)) := by
    rw [MvPolynomial.map_eval, MvPolynomial.map_map, compatible]
  let split (x : sectionResidueZeros Q I) (p : T) : sectionResidueZeros Q (J p) :=
    ⟨project p ∘ x.val, (value p x.val).trans ((congrArg (project p) x.property).trans (map_zero _))⟩
  have injective : Function.Injective split := by
    intro x y eq
    apply Subtype.ext
    funext i
    apply crt.injective
    funext p
    exact congrArg (fun z : sectionResidueZeros Q (J p) ↦ z.val i) (congrFun eq p)
  have surjective : Function.Surjective split := by
    intro z
    let x (i : Fin n) := crt.symm (fun p ↦ (z p).val i)
    have recover (p : T) : project p ∘ x = (z p).val := funext fun i ↦
      congrFun (crt.apply_symm_apply (fun j ↦ (z j).val i)) p
    have zero : x ∈ sectionResidueZeros Q I := by
      apply crt.injective
      funext p
      change project p (eval x _) = project p 0
      rw [← value, recover, map_zero]
      exact (z p).property
    exact ⟨⟨x, zero⟩, funext fun p ↦ Subtype.ext (recover p)⟩
  have count := Nat.card_congr (Equiv.ofBijective split ⟨injective,surjective⟩)
  rw [Nat.card_coe_set_eq, Nat.card_pi] at count
  simp only [Nat.card_coe_set_eq] at count
  have product := count.trans (T.prod_coe_sort (fun p ↦ (sectionResidueZeros Q (p^((factors I).count p))).ncard))
  rw [← factors_eq_normalizedFactors I]
  exact product

private theorem idealFactorNormProduct {K : Type} [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∏ p ∈ (normalizedFactors I).toFinset, p.absNorm^((normalizedFactors I).count p) = I.absNorm := by
  rw [← Finset.prod_multiset_map_count, ← map_multiset_prod, Ideal.prod_normalizedFactors_eq_self hI]

private theorem partialIdealNormProduct {K : Type} [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (S : Finset (Ideal (𝓞 K))) :
    ∏ p ∈ S, p.absNorm^((normalizedFactors I).count p) ≤ I.absNorm := by
  classical
  let T := (normalizedFactors I).toFinset
  let w (p : Ideal (𝓞 K)) := p.absNorm^((normalizedFactors I).count p)
  calc
    ∏ p ∈ S, w p ≤ ∏ p ∈ S ∪ T, w p := Finset.prod_le_prod_of_subset_of_one_le
      Finset.subset_union_left (fun p hp outside ↦ by
        have mem := Multiset.mem_toFinset.mp ((Finset.mem_union.mp hp).resolve_left outside)
        exact Nat.one_le_pow _ _ (Nat.pos_of_ne_zero
          (mt Ideal.absNorm_eq_zero_iff.mp (ne_zero_of_mem_normalizedFactors mem))))
    _ = ∏ p ∈ T, w p := (Finset.prod_subset Finset.subset_union_right (fun p _ hp ↦ by
      simp [w, Multiset.count_eq_zero_of_notMem (fun h ↦ hp (Multiset.mem_toFinset.mpr h))])).symm
    _ = _ := idealFactorNormProduct I hI

/-- A cubed density costs one inverse ideal norm, with a single copy of
the norm of the grid content for all exceptional primes combined. -/
theorem sectionCubic_idealDensity {K : Type} [Field K] [NumberField K] {n : ℕ}
    (Q : Poly (𝓞 K) (n+1)) (hom : Q.IsHomogeneous 3) (nz : sectionGridContent Q ≠ ⊥)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    (sectionResidueZeros Q I).ncard^3 * I.absNorm ≤
      27^(normalizedFactors I).toFinset.card * (sectionGridContent Q).absNorm * (I.absNorm^(n+1))^3 := by
  classical
  let S := (normalizedFactors I).toFinset
  let c := sectionGridContent Q
  let w (p : Ideal (𝓞 K)) := p.absNorm^((normalizedFactors c).count p)
  let J (p : Ideal (𝓞 K)) := p^((normalizedFactors I).count p)
  have norm : ∏ p ∈ S, (J p).absNorm = I.absNorm := by
    simpa only [J, map_pow] using idealFactorNormProduct I hI
  have pointwise (p) (hp : p ∈ S) :
      (sectionResidueZeros Q (J p)).ncard^3 * (J p).absNorm ≤
        27 * w p * ((J p).absNorm^(n+1))^3 := by
    have prime := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
    let := Ideal.isPrime_of_prime prime
    exact sectionCubic_primePowerDensity Q hom nz p prime.ne_zero _
  calc
    _ = ∏ p ∈ S, ((sectionResidueZeros Q (J p)).ncard^3 * (J p).absNorm) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow, norm, sectionResidueZeros_crt Q I hI]
    _ ≤ ∏ p ∈ S, (27 * w p * ((J p).absNorm^(n+1))^3) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) pointwise
    _ = 27^S.card * (∏ p ∈ S, w p) * (I.absNorm^(n+1))^3 := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_pow, Finset.prod_pow, norm]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (partialIdealNormProduct c nz S))

/-- Any fixed cost per distinct prime divisor is absorbed by an arbitrarily
small power of the norm, uniformly in the ideal over this number field. -/
theorem idealPrimeSupport_weight (K : Type) [Field K] [NumberField K]
    {b η : ℝ} (hb : 1 ≤ b) (hη : 0 < η) :
    ∃ C ≥ (1:ℝ), ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      b^(normalizedFactors I).toFinset.card ≤ C*(I.absNorm:ℝ)^η := by
  classical
  obtain ⟨L, large⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop b))
  let small := Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) L
  refine ⟨b^small.toFinset.card, one_le_pow₀ hb, ?_⟩
  intro I hI
  let S := (normalizedFactors I).toFinset
  let weight (p : Ideal (𝓞 K)) := (p.absNorm:ℝ)^((normalizedFactors I).count p)
  have pointwise (p) (hp : p ∈ S) :
      b ≤ (if p.absNorm < L then b else 1) * (weight p)^η := by
    have mem := Multiset.mem_toFinset.mp hp
    have pos := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (ne_zero_of_mem_normalizedFactors mem))
    have unit : 1 ≤ (p.absNorm:ℝ) := by exact_mod_cast pos
    split_ifs with range
    · exact le_mul_of_one_le_right (zero_le_one.trans hb) (Real.one_le_rpow (one_le_pow₀ unit) hη.le)
    · rw [one_mul]
      exact (large p.absNorm (Nat.le_of_not_gt range)).trans (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (le_self_pow₀ unit (Multiset.count_pos.mpr mem).ne') hη.le)
  have coeff : ∏ p ∈ S, (if p.absNorm < L then b else 1) ≤ b^small.toFinset.card := by
    rw [← Finset.prod_filter, Finset.prod_const]
    apply pow_le_pow_right₀ hb (Finset.card_le_card _)
    intro p hp
    exact small.mem_toFinset.mpr (Finset.mem_filter.mp hp).2.le
  have prod : ∏ p ∈ S, (weight p)^η = (I.absNorm:ℝ)^η := by
    rw [Real.finsetProd_rpow _ _ (fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _)]
    congr 1
    exact_mod_cast idealFactorNormProduct I hI
  calc
    _ = ∏ _p ∈ S, b := (Finset.prod_const b).symm
    _ ≤ ∏ p ∈ S, ((if p.absNorm < L then b else 1)*(weight p)^η) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans hb) pointwise
    _ ≤ _ := by rw [Finset.prod_mul_distrib, prod]; exact mul_le_mul_of_nonneg_right coeff (by positivity)

end DimensionGrowth
