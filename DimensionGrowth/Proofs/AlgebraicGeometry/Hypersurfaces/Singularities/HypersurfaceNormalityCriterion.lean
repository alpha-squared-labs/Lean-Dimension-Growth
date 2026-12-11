/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.HypersurfaceLocalNormality
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.CompleteIntersectionPairs
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! A hypersurface that is smooth at each height-one point is normal.
For a fraction with denominator D, we test membership in (F,D) at its
minimal primes, including all components of this possibly nonreduced
intersection. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- At a prime with normal localization, an integral fraction has a
representative whose denominator avoids the prime. -/
theorem integralFraction_localDivisibility {A : Type} [CommRing A] [IsDomain A]
    (p : Ideal A) [p.IsPrime] (normal : IsIntegrallyClosed (Localization.AtPrime p))
    (a d : A) (x : FractionRing A) (integral : IsIntegral A x)
    (fraction : x*algebraMap A (FractionRing A) d=algebraMap A (FractionRing A) a) :
    ∃ s ∉ p, s*a∈Ideal.span {d} := by
  let B := Localization.AtPrime p
  let L := FractionRing A
  obtain ⟨b,hb⟩ := (isIntegrallyClosed_iff L).mp normal (integral.tower_top (A:=B))
  have div : algebraMap A B d∣algebraMap A B a := by
    refine ⟨b,IsFractionRing.injective B L ?_⟩
    rw [map_mul,←IsScalarTower.algebraMap_apply,←IsScalarTower.algebraMap_apply,hb,mul_comm]
    exact fraction.symm
  have inside : algebraMap A B a∈(Ideal.span {d}).map (algebraMap A B) := by
    rw [Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton]
    exact div
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl B _ a).mp inside

/-- If all ambient height-two components of the denominator intersect
the smooth locus of an integral hypersurface, every integral fraction
is regular on the whole affine hypersurface. -/
theorem hypersurface_normal_of_smoothDivisors {k : Type} [Field k] {n : ℕ} (F : Poly k (n+1))
    (irr : Irreducible F)
    (smooth : ∀ D : Poly k (n+1), ¬ F∣D → ∀ P∈(Ideal.span {F,D}).minimalPrimes,
      ∃ j, pderiv j F∉P) : IsIntegrallyClosed (Poly k (n+1) ⧸ Ideal.span {F}) := by
  let I := Ideal.span {F}
  let _ : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  let R := Poly k (n+1)
  let A := R ⧸ I
  let L := FractionRing A
  let q := Ideal.Quotient.mk I
  apply (isIntegrallyClosed_iff L).mpr
  intro x ix
  obtain ⟨a,d,repr⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors A) x
  obtain ⟨N,hN⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨D,hD⟩ := Ideal.Quotient.mk_surjective d.val
  have frac : x*algebraMap A L (q D)=algebraMap A L (q N) := by
    rw [show q D=d.val from hD,show q N=a from hN,←repr]
    exact IsLocalization.mk'_spec L a d
  have proper : ¬F∣D := fun div ↦ (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
    (hD.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr div)))
  let J := Ideal.span {F,D}
  have image : J.map q=Ideal.span {q D} := by
    rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
      show q F=0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self F),
      Ideal.span_insert,Ideal.span_singleton_zero,bot_sup_eq]
  have lift : (Ideal.span {q D}).comap q=J := by
    rw [←image,J.comap_map_of_surjective q Ideal.Quotient.mk_surjective,sup_eq_left]
    change RingHom.ker (Ideal.Quotient.mk I)≤J
    rw [Ideal.mk_ker]
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert ..))
  have global : N∈J := by
    apply polynomialPair_detectedAtMinimalPrimes F D irr.ne_zero (irr.isRelPrime_iff_not_dvd.mpr proper)
    intro P minP
    let _ : P.IsPrime := minP.isPrime
    let p := P.map q
    have kerle : RingHom.ker q≤P := by
      rw [Ideal.mk_ker]
      exact (Ideal.span_singleton_le_iff_mem _).mpr (minP.le (Ideal.subset_span (Set.mem_insert ..)))
    let _ : p.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective kerle
    have back : p.comap q=P := (P.comap_map_of_surjective q Ideal.Quotient.mk_surjective).trans (sup_eq_left.mpr kerle)
    obtain ⟨j,good⟩ := smooth D proper P minP
    have height := Ideal.height_le_encard_of_mem_minimalPrimes_span minP
    have cap : ({F,D} : Set R).encard≤2 := by
      simpa only [Set.encard_singleton,one_add_one_eq_two] using Set.encard_insert_le {D} F
    have normal := hypersurface_heightTwo_localNormal irr p (back ▸ height.trans cap) (back ▸ good)
    obtain ⟨s,ns,localMem⟩ := integralFraction_localDivisibility p normal (q N) (q D) x ix frac
    obtain ⟨s₀,hs⟩ := Ideal.Quotient.mk_surjective s
    have original : s₀∉P := fun h ↦ ns (hs ▸ (back.symm ▸ h : s₀∈p.comap q))
    refine ⟨s₀,original,?_⟩
    change s₀*N∈J
    rw [←lift]
    change q (s₀*N)∈Ideal.span {q D}
    rw [map_mul,show q s₀=s from hs]
    exact localMem
  have inside : N∈(Ideal.span {q D}).comap q := lift.symm ▸ global
  have divides : q D∣q N := Ideal.mem_span_singleton.mp inside
  obtain ⟨b,hb⟩ := divides
  refine ⟨b,IsUnit.mul_right_inj (IsLocalization.map_units L d) |>.mp ?_⟩
  rw [←show q D=d.val from hD]
  change algebraMap A L (q D)*algebraMap A L b=algebraMap A L (q D)*x
  rw [←map_mul,←hb,mul_comm _ x,frac]

end DimensionGrowth
