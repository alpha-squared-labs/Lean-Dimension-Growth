/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveTorsionSections
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveAffineCenters
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! A single affine normalization covers the complement of any prescribed
point of a proper regular geometric curve. Every section of a multiple of
that point already belongs to this affine coordinate ring. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsDedekindDomain Polynomial
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections

variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]
  (f : C ⟶ Spec (.of k)) [IsProper f] (dim : topologicalKrullDim C = 1)
  (regular : ∀ x : closedPoints C, IsDiscreteValuationRing (C.presheaf.stalk x.val))

omit [IsAlgClosed k] [AlgebraicGeometry.IsNoetherian C] in
include f dim in
private theorem exists_closed_ne (o : closedPoints C) : ∃ y : closedPoints C, y ≠ o := by
  have : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x,nxo,hx⟩ := nonempty_inter_closedPoints (Z := ({o.val} : Set C)ᶜ)
    ⟨genericPoint C,(closedPoint_ne_curveGeneric o dim).symm⟩ o.property.isOpen_compl.isLocallyClosed
  exact ⟨⟨x,hx⟩,fun eq ↦ nxo (congrArg Subtype.val eq)⟩

include regular dim in
/-- Every prescribed closed point occurs as the sole pole of a transcendental
parameter. The weak Riemann inequality supplies a zero at a second point. -/
theorem geometricCurve_singlePoleParameter (o : closedPoints C) :
    letI := (EtaleField.functionFieldConstants f).toAlgebra
    ∃ t : C.functionField, Transcendental k t ∧
      ∀ x : closedPoints C, 0 ≤ C.ord t x.val ↔ x ≠ o := by
  let := (EtaleField.functionFieldConstants f).toAlgebra
  obtain ⟨y,ne⟩ := exists_closed_ne f dim o
  obtain ⟨m,hm⟩ := geometricCurve_uniform_effective_degree f dim regular
  let D := (m+1) • WeilDivisor.ofPoint o - WeilDivisor.ofPoint y
  obtain ⟨a,ha⟩ := hm D (by simp [D])
  let P := ordinaryClosedPrincipalDivisor C dim a
  have away (z : closedPoints C) (nz : z ≠ o) : (WeilDivisor.ofPoint y).coeff z ≤ P.coeff z := by
    have h := (WeilDivisor.nonneg_iff _).mp ha z
    rw [WeilDivisor.coeff_add,WeilDivisor.coeff_sub,WeilDivisor.coeff_nsmul,
      WeilDivisor.coeff_ofPoint_of_ne nz] at h
    dsimp only [P]
    omega
  have pole : ¬ 0 ≤ P.coeff o := by
    intro nonneg
    have eff : 0 ≤ P - WeilDivisor.ofPoint y := sub_nonneg.mpr (WeilDivisor.le_iff.mpr fun z ↦ by
      by_cases h : z = o
      · simpa [h,WeilDivisor.coeff_ofPoint_of_ne ne.symm] using nonneg
      · exact away z h)
    have hd := WeilDivisor.degree_nonneg eff
    rw [map_sub,properCurve_principalDivisor_degree f dim regular,WeilDivisor.degree_ofPoint] at hd
    omega
  have nc : a.toMul.val ∉ Set.range (algebraMap k C.functionField) := by
    intro mem
    have zero := ordinaryClosedPrincipalDivisor_constant f dim a mem
    exact pole (by simp [P,zero])
  have tr : Transcendental k a.toMul.val := by
    intro alg
    apply nc
    apply IntermediateField.mem_bot.mp
    rw [← IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k C.functionField)]
    exact mem_algebraicClosure_iff.mpr alg
  refine ⟨a.toMul.val,tr,fun z ↦ ?_⟩
  rw [← ordinaryClosedPrincipalDivisor_coeff C dim a]
  exact ⟨fun h eq ↦ pole (eq ▸ h),
    fun h ↦ ((WeilDivisor.nonneg_iff _).mp (WeilDivisor.ofPoint_nonneg y) z).trans (away z h)⟩

/-- Coordinates and centers of the complement of one closed point, with the
coordinate ring embedded in the original function field. -/
structure PuncturedAffineChart [Algebra k C.functionField] (o : closedPoints C) where
  coord : Subalgebra k C.functionField
  dedekind : IsDedekindDomain coord
  fractions : IsFractionRing coord C.functionField
  finiteType : Algebra.FiniteType k coord
  notField : ¬ IsField coord
  points : IsDedekindDomain.HeightOneSpectrum coord ≃ {x : closedPoints C // x ≠ o}
  centers : ∀ p, letI := dedekind; letI := fractions; affinePrimeHasCenter p (points p).val

attribute [instance] PuncturedAffineChart.dedekind PuncturedAffineChart.fractions PuncturedAffineChart.finiteType

include regular dim in
/-- The integral closure of the polynomial ring in a one-pole parameter
provides all points of the puncture as its distinct height-one primes. -/
theorem geometricCurve_puncturedAffineChart (o : closedPoints C) :
    letI := (EtaleField.functionFieldConstants f).toAlgebra
    Nonempty (PuncturedAffineChart (k := k) o) := by
  let := (EtaleField.functionFieldConstants f).toAlgebra
  obtain ⟨t,tr,away⟩ := geometricCurve_singlePoleParameter f dim regular o
  obtain ⟨g,ht,finite⟩ := geometricCurve_rationalParameterMap f dim t tr
  let := g.toRingHom.toAlgebra
  let φ := g.toRingHom.comp (algebraMap k[X] (RatFunc k))
  let := φ.toAlgebra
  have : IsScalarTower k[X] (RatFunc k) C.functionField := .of_algebraMap_eq' rfl
  have : FiniteDimensional (RatFunc k) C.functionField := finite
  have base (c : k) : φ (Polynomial.C c) = EtaleField.functionFieldConstants f c := by
    change g (algebraMap k[X] (RatFunc k) (Polynomial.C c)) = _
    rw [RatFunc.algebraMap_C]
    exact g.commutes c
  have : IsScalarTower k k[X] C.functionField := .of_algebraMap_eq fun c ↦ (base c).symm
  let A := integralClosure k[X] C.functionField
  have : Module.Finite k[X] A := finite_polynomial_normalization_of_perfect k C.functionField
  have : IsDedekindDomain A := polynomialNormalization_dedekind k C.functionField
  have : IsFractionRing A C.functionField :=
    IsIntegralClosure.isFractionRing_of_finite_extension k[X] (RatFunc k) C.functionField A
  have : Algebra.FiniteType k A := Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  have : C.IsSeparated := ⟨by rw [← Limits.terminal.comp_from f]; infer_instance⟩
  have over : (algebraMap A C.functionField).comp (algebraMap k A) = EtaleField.functionFieldConstants f :=
    (IsScalarTower.algebraMap_eq k A C.functionField).symm
  let c := affinePrimeCenter f (algebraMap k A) over dim regular
  have image (x : closedPoints C) : x ∈ Set.range c ↔ x ≠ o := by
    rw [← away]
    apply affinePrimeCenter_range_parameter f (algebraMap k A) over dim regular t
    · change g (algebraMap k[X] (RatFunc k) X) = t
      rwa [RatFunc.algebraMap_X]
    · exact base
  obtain ⟨y,hy⟩ := exists_closed_ne f dim o
  obtain ⟨p,_⟩ := (image y).mpr hy
  have nf : ¬ IsField A := Ring.not_isField_of_ne_of_ne p.ne_bot p.isPrime.ne_top
  let eq := (Equiv.ofInjective c (affinePrimeCenter_injective f _ over dim regular)).trans
    (Equiv.subtypeEquivRight image)
  refine ⟨⟨A.restrictScalars k,inferInstanceAs (IsDedekindDomain A),
    inferInstanceAs (IsFractionRing A C.functionField),inferInstanceAs (Algebra.FiniteType k A),nf,eq,
    fun p ↦ affinePrimeCenter_hasCenter f _ over dim regular p⟩⟩

variable [Algebra k C.functionField] {o : closedPoints C} (U : PuncturedAffineChart (k := k) o)

omit [IsAlgClosed k] in
include regular in
/-- The affine coordinate ring is exactly the functions regular at every
ordinary closed point of the puncture. -/
theorem PuncturedAffineChart.mem_coord_iff (w : C.functionField) :
    w ∈ U.coord ↔ ∀ x : closedPoints C, x ≠ o → 0 ≤ C.ord w x.val := by
  let A := U.coord
  constructor
  · intro hw x hx
    obtain ⟨p,eq⟩ := U.points.surjective ⟨x,hx⟩
    obtain ⟨e,he⟩ := U.centers p
    have px : (U.points p).val = x := congrArg Subtype.val eq
    rw [← px]
    have := regular (U.points p).val
    apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp
    refine ⟨e (algebraMap A (Localization.AtPrime p.asIdeal) ⟨w,hw⟩),?_⟩
    rw [he,← IsScalarTower.algebraMap_apply]
    rfl
  · intro h
    suffices w ∈ (⊥ : Subalgebra A C.functionField) by
      obtain ⟨u,hu⟩ := Algebra.mem_bot.mp this
      exact hu ▸ u.property
    rw [← HeightOneSpectrum.iInf_localization_eq_bot A,Algebra.mem_iInf]
    intro p
    obtain ⟨e,he⟩ := U.centers p
    have := regular (U.points p).val
    obtain ⟨v,hv⟩ : ∃ v, algebraMap (C.presheaf.stalk (U.points p).val.val) C.functionField v = w := (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr
      (h (U.points p).val (U.points p).property)
    obtain ⟨a,s,hs⟩ := IsLocalization.exists_mk'_eq p.asIdeal.primeCompl (e.symm v)
    change ∃ (a b : A) (_ : b ∈ p.asIdeal.primeCompl), w =
      algebraMap A C.functionField a * (algebraMap A C.functionField b)⁻¹
    refine ⟨a,s.val,s.property,?_⟩
    rw [← hv,← e.apply_symm_apply v,he,← hs,← div_eq_mul_inv,eq_div_iff]
    · rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime p.asIdeal) C.functionField,← map_mul,
        IsLocalization.mk'_spec,← IsScalarTower.algebraMap_apply]
    · exact (map_ne_zero_iff _ (IsFractionRing.injective A C.functionField)).mpr
        (nonZeroDivisors.ne_zero (p.asIdeal.primeCompl_le_nonZeroDivisors s.property))

omit [IsAlgClosed k] [IsProper f] in
include regular in
/-- No denominator correction is needed for the fixed complete linear systems
used to compare bounded moving divisors. -/
theorem PuncturedAffineChart.section_mem_coord
    (scalars : algebraMap k C.functionField = EtaleField.functionFieldConstants f)
    (N : ℕ) (w : ordinaryDivisorSections (k := k) (N • WeilDivisor.ofPoint o)) :
    (w : C.functionField) ∈ U.coord := by
  rw [U.mem_coord_iff regular]
  intro x hx
  by_cases nz : (w : C.functionField) = 0
  · simp [nz]
  have h := (mem_ordinaryDivisorSections_iff f scalars regular _ _).mp w.property nz x
  simpa [WeilDivisor.coeff_nsmul,WeilDivisor.coeff_ofPoint_of_ne hx] using h

end DimensionGrowth.EtaleCompactSections
