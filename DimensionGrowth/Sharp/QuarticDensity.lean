/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionResidueColumns
import DimensionGrowth.Proofs.Arithmetic.Divisibility.IdealDivisors
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public import DimensionGrowth.Sharp.QuarticResidues
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionIdealDensity

/-! Quartic version of SectionIdealDensity.  -/

public noncomputable section
open MvPolynomial NumberField UniqueFactorizationMonoid Filter
namespace DimensionGrowth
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

/-- A fourth power of the density costs one inverse ideal norm, with a single copy of
the norm of the grid content for all exceptional primes combined. -/
theorem sectionQuartic_idealDensity {K : Type} [Field K] [NumberField K] {n : ℕ}
    (Q : Poly (𝓞 K) (n+1)) (hom : Q.IsHomogeneous 4) (nz : quarticGridContent Q ≠ ⊥)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    (sectionResidueZeros Q I).ncard^4 * I.absNorm ≤
      256^(normalizedFactors I).toFinset.card * (quarticGridContent Q).absNorm * (I.absNorm^(n+1))^4 := by
  classical
  let S := (normalizedFactors I).toFinset
  let c := quarticGridContent Q
  let w (p : Ideal (𝓞 K)) := p.absNorm^((normalizedFactors c).count p)
  let J (p : Ideal (𝓞 K)) := p^((normalizedFactors I).count p)
  have norm : ∏ p ∈ S, (J p).absNorm = I.absNorm := by
    simpa only [J, map_pow] using idealFactorNormProduct I hI
  have pointwise (p) (hp : p ∈ S) :
      (sectionResidueZeros Q (J p)).ncard^4 * (J p).absNorm ≤
        256 * w p * ((J p).absNorm^(n+1))^4 := by
    have prime := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
    let := Ideal.isPrime_of_prime prime
    exact sectionQuartic_primePowerDensity Q hom nz p prime.ne_zero _
  calc
    _ = ∏ p ∈ S, ((sectionResidueZeros Q (J p)).ncard^4 * (J p).absNorm) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow, norm, sectionResidueZeros_crt Q I hI]
    _ ≤ ∏ p ∈ S, (256 * w p * ((J p).absNorm^(n+1))^4) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) pointwise
    _ = 256^S.card * (∏ p ∈ S, w p) * (I.absNorm^(n+1))^4 := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_pow, Finset.prod_pow, norm]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (partialIdealNormProduct c nz S))

end DimensionGrowth
