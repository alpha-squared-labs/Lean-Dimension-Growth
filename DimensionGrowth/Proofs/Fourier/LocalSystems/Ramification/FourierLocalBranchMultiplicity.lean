/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! The local length of an ideal quotient in a specified branch ring. This
extends the localization model in TauCeti.RingTheory.DedekindDomain.Length
to any chosen local ring realizing that localization, in particular a stalk. -/
public noncomputable section
open Ideal IsLocalRing UniqueFactorizationMonoid
namespace DimensionGrowth.Fourier
theorem branchLength_eq_primeMultiplicity {A R : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing R] [Algebra A R] [IsLocalRing R] (P : Ideal A) [P.IsPrime]
    [IsLocalization.AtPrime R P] (hp : P ≠ ⊥) (I : Ideal A) (nz : I ≠ ⊥) :
    (Module.length R (R ⧸ I.map (algebraMap A R))).toNat = multiplicity P I := by
  classical
  have : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R (P.primeCompl_le_nonZeroDivisors)
  have : P.IsMaximal := Ideal.IsPrime.isMaximal ‹_› hp
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hp R
  obtain ⟨Q,coprime,fac⟩ := eq_prime_pow_mul_coprime nz P
  have away : ¬ Q ≤ P := fun h ↦ Ideal.IsMaximal.ne_top ‹_› (by rwa [sup_of_le_left h] at coprime)
  have image : I.map (algebraMap A R) = maximalIdeal R ^ (normalizedFactors I).count P := by
    conv_lhs => rw [fac]
    rw [Ideal.map_mul,Ideal.map_pow,IsLocalization.AtPrime.map_eq_maximalIdeal,
      IsLocalization.AtPrime.map_eq_top_of_not_le R away,mul_top]
  rw [image,IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,ENat.toNat_natCast,
    multiplicity_eq_of_emultiplicity_eq_some (emultiplicity_eq_count_normalizedFactors
      (prime_of_isPrime hp inferInstance).irreducible nz),normalize_eq]
end DimensionGrowth.Fourier
