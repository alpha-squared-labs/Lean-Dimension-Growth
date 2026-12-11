/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveMarkedIdealIncidence
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveAffineCenters
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! A function from a normalized affine chart vanishes at an ordered
list of points of the proper curve with their full collision multiplicity
exactly when it belongs to the product of their affine ideals. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory IsDedekindDomain Topology TensorProduct
namespace DimensionGrowth.CurveMarkedIdeal

/-- The exponent of the maximal ideal in a DVR measures the ordinary order
of a nonzero element. -/
theorem mem_maximalIdeal_pow_iff_ord {L : Type*} [CommRing L] [IsDomain L]
    [IsDiscreteValuationRing L] (a : L) (ha : a ≠ 0) (n : ℕ) :
    a ∈ IsLocalRing.maximalIdeal L ^ n ↔ n ≤ (Ring.ord L a).toNat := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible L
  obtain ⟨m,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton,u.isUnit.dvd_mul_left,
    pow_dvd_pow_iff hπ.ne_zero hπ.not_isUnit,Ring.ord_eq_addVal,
    IsDiscreteValuationRing.addVal_def' u hπ]
  simp

variable {k R : Type} [Field k] [CommRing R] [IsDedekindDomain R]
  {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C] [Algebra R C.functionField]
  [IsFractionRing R C.functionField]
variable (f : C ⟶ Spec (.of k)) [IsProper f] [C.IsSeparated] (r : k →+* R)
  (scalars : (algebraMap R C.functionField).comp r = EtaleField.functionFieldConstants f)
  (dim : topologicalKrullDim C = 1)
  (regular : ∀ x : closedPoints C, IsDiscreteValuationRing (C.presheaf.stalk x.val))

open EtaleCompactSections in
/-- Powers of the affine maximal ideal cut out the corresponding ordinary
order condition on the proper curve. -/
theorem mem_affinePrime_pow_iff_curveOrder (p : HeightOneSpectrum R) (a : R) (ha : a ≠ 0) (n : ℕ) :
    a ∈ p.asIdeal ^ n ↔ (n : ℤ) ≤ C.ord (algebraMap R C.functionField a)
      (affinePrimeCenter f r scalars dim regular p).val := by
  let L := Localization.AtPrime p.asIdeal
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R p.ne_bot L
  have hL : algebraMap R L a ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R L)).mpr ha
  rw [affinePrimeCenter_regularOrder f r scalars dim regular p a ha,Int.ofNat_le,
    ← mem_maximalIdeal_pow_iff_ord _ hL,← IsLocalization.AtPrime.under_maximalIdeal_pow p.asIdeal L n]
  rfl

/-- Number of occurrences of a prime in an ordered list of marked points. -/
def markMultiplicity {ι P : Type*} [Fintype ι] (p : ι → P) (x : P) : ℕ := by
  classical
  exact (Finset.univ.filter fun i ↦ p i = x).card

open EtaleCompactSections in
/-- At coincident centers the ideal product adds all their multiplicities. -/
theorem mem_affinePrime_product_iff_curveOrder {ι : Type*} [Fintype ι]
    (p : ι → HeightOneSpectrum R) (a : R) (ha : a ≠ 0) :
    a ∈ ∏ i, (p i).asIdeal ↔ ∀ q : HeightOneSpectrum R, (markMultiplicity p q : ℤ) ≤
      C.ord (algebraMap R C.functionField a) (affinePrimeCenter f r scalars dim regular q).val := by
  classical
  simp_rw [← mem_affinePrime_pow_iff_curveOrder f r scalars dim regular _ _ ha]
  let s := Finset.univ.image p
  have prod : (∏ i, (p i).asIdeal) = ∏ q ∈ s, q.asIdeal ^ markMultiplicity p q :=
    Finset.prod_comp (s := Finset.univ) HeightOneSpectrum.asIdeal p
  have inf := HeightOneSpectrum.inf_pow_eq_prod s (markMultiplicity p) id (fun _ _ _ _ hij ↦ hij)
  simp only [id_eq] at inf
  rw [prod,← inf,Finset.inf_eq_iInf]
  simp only [Submodule.mem_iInf]
  constructor
  · intro h q
    by_cases hq : q ∈ s
    · exact h q hq
    · have empty : (Finset.univ.filter fun i ↦ p i = q) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        exact fun i _ eq ↦ hq (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩)
      simp [markMultiplicity,empty]
  · exact fun h q _ ↦ h q

variable {B ι : Type} [CommRing B] [Algebra k B] [IsNoetherianRing B]
  [Algebra k R] [Algebra.FiniteType k R] [Fintype ι]

open EtaleCompactSections in
/-- For a family of regular sections and moving affine points the simultaneous
ordinary order condition on their proper-curve centers is constructible.
The kernel presentation allows arbitrary coincidences among the sections. -/
theorem marked_curveOrder_incidence_constructible (e : ι → R →ₐ[k] B) (z : B ⊗[k] R) :
    ∃ S : Set (PrimeSpectrum B), IsConstructible S ∧ ∀ (b : B →ₐ[k] k)
      (p : ι → HeightOneSpectrum R), (∀ i, RingHom.ker (b.comp (e i)).toRingHom = (p i).asIdeal) →
      specialize b z ≠ 0 → (parameterPoint b ∈ S ↔ ∀ q : HeightOneSpectrum R,
        (markMultiplicity p q : ℤ) ≤ C.ord (algebraMap R C.functionField (specialize b z))
          (affinePrimeCenter f r scalars dim regular q).val) := by
  obtain ⟨S,hS,h⟩ := sectionProduct_incidence_constructible e z
  refine ⟨S,hS,fun b p hp hz ↦ ?_⟩
  rw [h,sectionProduct]
  simp_rw [hp]
  exact mem_affinePrime_product_iff_curveOrder f r scalars dim regular p _ hz

end DimensionGrowth.CurveMarkedIdeal
