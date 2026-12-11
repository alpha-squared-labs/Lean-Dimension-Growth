/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Finiteness.FinitePresentationLocal

/-! A finite dominant generically separable affine curve map contains an
étale chart obtained by deleting entire fibres of the parameter line.
The denominator belongs to the base ring rather than merely to the
finite algebra. -/

@[expose] public noncomputable section
namespace DimensionGrowth.CurveInterpolation

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

/-- Separability is independent of the chosen models of the two
fraction fields. Both squares are checked on elements of the original
domain before extending across its localization. -/
theorem separable_fractionRing_of_models {P R K F : Type*} [CommRing P] [IsDomain P]
    [CommRing R] [IsDomain R] [Algebra P R] [Module.IsTorsionFree P R]
    [Field K] [Field F] [Algebra P K] [IsFractionRing P K] [Algebra R F] [IsFractionRing R F]
    [Algebra P F] [Algebra K F] [IsScalarTower P K F] [IsScalarTower P R F]
    [Algebra.IsSeparable K F] : Algebra.IsSeparable (FractionRing P) (FractionRing R) := by
  let b := IsLocalization.algEquiv (nonZeroDivisors P) K (FractionRing P)
  let t := IsLocalization.algEquiv (nonZeroDivisors R) F (FractionRing R)
  apply Algebra.IsSeparable.of_equiv_equiv b.toRingEquiv t.toRingEquiv
  apply IsLocalization.ringHom_ext (nonZeroDivisors P)
  ext a
  change algebraMap (FractionRing P) (FractionRing R) (b (algebraMap P K a)) =
    t (algebraMap K F (algebraMap P K a))
  rw [b.commutes,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply P R F,t.commutes,← IsScalarTower.algebraMap_apply]

private lemma exists_base_multiple {P R : Type*} [CommRing P] [Nontrivial P] [CommRing R]
    [IsDomain R] [Algebra P R] [Algebra.IsIntegral P R] {a : R} (nonzero : a ≠ 0) :
    ∃ u : P, u ≠ 0 ∧ a ∣ algebraMap P R u := by
  let I := Ideal.span {a}
  have hn : I.under P ≠ ⊥ := Ideal.under_ne_bot_of_integral_mem nonzero (Ideal.subset_span rfl)
    (Algebra.IsIntegral.isIntegral a)
  obtain ⟨u,hu,nu⟩ := (I.under P).ne_bot_iff.mp hn
  exact ⟨u,nu,Ideal.mem_span_singleton.mp (show algebraMap P R u ∈ I from hu)⟩

/-- For a torsion-free finite algebra over a noetherian domain with
separable extension of fraction fields, one nonzero element of the
base cuts out a chart étale over the original base. -/
theorem exists_finite_etale_parameter_chart {R A : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [CommRing A] [IsDomain A] [Algebra R A] [Module.Finite R A]
    [Module.IsTorsionFree R A] [Algebra.IsSeparable (FractionRing R) (FractionRing A)] :
    ∃ f : R, f ≠ 0 ∧ Algebra.Etale R (Localization.Away (algebraMap R A f)) := by
  let P := (⊥ : Ideal A)
  have : IsFractionRing A (Localization.AtPrime P) := by
    simpa [P,Ideal.primeCompl_bot] using Localization.isLocalization (M := P.primeCompl)
  have : Algebra.FormallyEtale R (FractionRing R) := .of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallyEtale (FractionRing R) (FractionRing A) := .of_isSeparable ..
  have : Algebra.FormallyEtale R (FractionRing A) := .comp R (FractionRing R) _
  have : Algebra.IsEtaleAt R P := .of_equiv
    ((IsLocalization.algEquiv (nonZeroDivisors A) (FractionRing A) (Localization.AtPrime P)).restrictScalars R)
  have : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨g,hg,chart⟩ := Algebra.exists_etale_of_isEtaleAt (R := R) P
  have ng : g ≠ 0 := hg
  obtain ⟨f,nonzero,a,eq⟩ := exists_base_multiple (P := R) ng
  refine ⟨f,nonzero,Algebra.basicOpen_subset_etaleLocus_iff_etale.mp ?_⟩
  have incl : PrimeSpectrum.basicOpen (algebraMap R A f) ≤ PrimeSpectrum.basicOpen g := by
    rw [eq]
    exact PrimeSpectrum.basicOpen_mul_le_left _ _
  exact fun p hp ↦ (Algebra.basicOpen_subset_etaleLocus_iff_etale.mpr chart) (incl hp)

/-- Any nonempty open of a chart obtained by inverting a base parameter
contains all primes over another principal open of the base. In
particular, passing to the moving-contact open can exclude only finitely
many additional scalar fibres when the base is a polynomial line. -/
theorem exists_base_open_inside_localized {P R : Type*} [CommRing P] [IsDomain P] [CommRing R]
    [IsDomain R] [Algebra P R] [Module.IsTorsionFree P R] [Algebra.IsIntegral P R]
    (f : P) (nf : f ≠ 0) (V : TopologicalSpace.Opens (PrimeSpectrum (Localization.Away (algebraMap P R f))))
    (nonempty : ∃ x : PrimeSpectrum (Localization.Away (algebraMap P R f)), x ∈ V) :
    ∃ u : P, u ≠ 0 ∧ PrimeSpectrum.basicOpen (algebraMap P (Localization.Away (algebraMap P R f)) u) ≤ V := by
  let S := Localization.Away (algebraMap P R f)
  have good : algebraMap P R f ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective P R)).mpr nf
  have : IsDomain S := IsLocalization.Away.isDomain S good
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨_,⟨_,⟨h,rfl⟩,rfl⟩,atx,inside⟩ := PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx V.isOpen
  have nh : h ≠ 0 := fun e ↦ (PrimeSpectrum.mem_basicOpen h x).mp atx (e ▸ x.asIdeal.zero_mem)
  obtain ⟨n,g,eq⟩ := IsLocalization.Away.surj (algebraMap P R f) h
  have ng : g ≠ 0 := by
    intro z
    rw [z,map_zero] at eq
    exact (mul_ne_zero nh ((IsLocalization.Away.algebraMap_isUnit (S := S) (algebraMap P R f)).pow n).ne_zero) eq
  obtain ⟨u,nu,b,ub⟩ := exists_base_multiple (P := P) ng
  have dvd : h ∣ algebraMap P S u := by
    rw [IsScalarTower.algebraMap_apply P R S,ub,map_mul,← eq,mul_assoc]
    exact dvd_mul_right _ _
  exact ⟨u,nu,fun z hz ↦ inside (fun hm ↦ hz (Ideal.mem_of_dvd _ dvd hm))⟩

end DimensionGrowth.CurveInterpolation
