/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveValuationCenter
public import Mathlib.RingTheory.DedekindDomain.Instances
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! The prime of an affine normalization induced by a regular curve point,
and comparison of the corresponding local rings inside the function field. -/
@[expose] public noncomputable section
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Integral functions on an affine normalization are regular at every
valuation ring containing the base, compatibly with the given embeddings. -/
theorem integralCoordinate_existsUnique_map {B A T F : Type*} [CommRing B] [CommRing A]
    [CommRing T] [IsDomain T] [Field F] [Algebra B F] [Algebra B A] [Algebra A F]
    [IsScalarTower B A F] [Algebra.IsIntegral B A] [Algebra B T] [Algebra T F]
    [IsScalarTower B T F] [IsFractionRing T F] [IsIntegrallyClosed T] :
    ∃! g : A →+* T, ∀ a, algebraMap T F (g a) = algebraMap A F a := by
  have ext := IsFractionRing.injective T F
  have ex (x : A) : ∃ y : T, algebraMap T F y = algebraMap A F x :=
    (isIntegrallyClosed_iff F).mp inferInstance
      (((Algebra.IsIntegral.isIntegral (R := B) x).map (IsScalarTower.toAlgHom B A F)).tower_top)
  choose g hg using ex
  let f : A →+* T := {
    toFun := g
    map_zero' := ext (by rw [hg,map_zero,map_zero])
    map_one' := ext (by rw [hg,map_one,map_one])
    map_add' := fun x y ↦ ext (by rw [hg,map_add,map_add,hg,hg])
    map_mul' := fun x y ↦ ext (by rw [hg,map_mul,map_mul,hg,hg]) }
  exact ⟨f,hg,fun t ht ↦ RingHom.ext (fun x ↦ ext ((ht x).trans (hg x).symm))⟩

section PrimeFractionField

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F] [Algebra A F] [IsFractionRing A F]
    (P : Ideal A) [P.IsPrime]

/-- The canonical inclusion of a prime localization into the specified fraction field. -/
scoped instance normalizationPrimeFieldAlgebra : Algebra (Localization.AtPrime P) F :=
  (IsLocalization.map F (T := nonZeroDivisors A) (RingHom.id A) P.primeCompl_le_nonZeroDivisors).toAlgebra

scoped instance normalizationPrimeFieldTower : IsScalarTower A (Localization.AtPrime P) F :=
  IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ _ P.primeCompl_le_nonZeroDivisors

scoped instance normalizationPrimeFractionRing : IsFractionRing (Localization.AtPrime P) F :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl _ _

end PrimeFractionField

section LocalRing
variable {A T F : Type*} [CommRing A] [IsDedekindDomain A] [CommRing T]
  [IsDomain T] [IsLocalRing T] [Field F] [Algebra T F] [IsFractionRing T F] [Algebra A F]
  [IsFractionRing A F] (g : A →+* T) (over : ∀ a, algebraMap T F (g a) = algebraMap A F a)
local notation "q" => (IsLocalRing.maximalIdeal T).comap g

omit [IsDedekindDomain A] [IsDomain T] in
theorem coordinateDenominators (d : (q).primeCompl) : IsUnit (g d.val) :=
  not_not.mp d.property

/-- Localization at the contraction of the maximal ideal gives the canonical
local homomorphism from the affine model to the valuation ring of the point. -/
def normalizedPrimeToLocal : Localization.AtPrime (q) →+* T :=
  IsLocalization.lift (coordinateDenominators g)

omit [IsDedekindDomain A] [IsDomain T] in
theorem normalizedPrimeToLocal_algebraMap (a : A) :
    normalizedPrimeToLocal g (algebraMap A (Localization.AtPrime (q)) a) = g a :=
  IsLocalization.lift_eq (S := Localization.AtPrime (q)) (coordinateDenominators g) a

instance : IsLocalHom (normalizedPrimeToLocal g) := by
  constructor
  intro z hz
  obtain ⟨a,d,rfl⟩ := IsLocalization.exists_mk'_eq (q).primeCompl z
  apply (IsLocalization.AtPrime.isUnit_mk'_iff _ _ a d).mpr
  intro bad
  have eq := IsLocalization.mk'_spec (Localization.AtPrime (q)) a d
  have he := congrArg (normalizedPrimeToLocal g) eq
  rw [map_mul,normalizedPrimeToLocal_algebraMap,normalizedPrimeToLocal_algebraMap] at he
  exact bad (he ▸ hz.mul (coordinateDenominators g d))

include over in
omit [IsFractionRing T F] [IsDomain T] in
/-- This localization map agrees with the prescribed inclusion in the function field. -/
theorem normalizedPrimeToLocal_over (z : Localization.AtPrime (q)) :
    algebraMap T F (normalizedPrimeToLocal g z) = algebraMap (Localization.AtPrime (q)) F z := by
  have eq : (algebraMap T F).comp (normalizedPrimeToLocal g) = algebraMap (Localization.AtPrime (q)) F := by
    apply IsLocalization.ringHom_ext (q).primeCompl
    ext a
    change algebraMap T F (normalizedPrimeToLocal g (algebraMap A (Localization.AtPrime (q)) a)) =
      algebraMap (Localization.AtPrime (q)) F (algebraMap A (Localization.AtPrime (q)) a)
    rw [normalizedPrimeToLocal_algebraMap,over,← IsScalarTower.algebraMap_apply]
  exact DFunLike.congr_fun eq z

include over in
/-- If the contracted prime is nonzero, its localization equals the local ring
of the center, compatibly with the embeddings in the function field. -/
def normalizedPrimeLocalEquiv (nz : (q) ≠ ⊥) : Localization.AtPrime (q) ≃+* T := by
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A nz (Localization.AtPrime (q))
  exact RingEquiv.ofBijective (normalizedPrimeToLocal g)
    (valuationRing_bijective_of_commonField (normalizedPrimeToLocal g) (normalizedPrimeToLocal_over g over))

include over in
theorem normalizedPrimeLocalEquiv_over (nz : (q) ≠ ⊥) (a : Localization.AtPrime (q)) :
    algebraMap T F (normalizedPrimeLocalEquiv g over nz a) = algebraMap (Localization.AtPrime (q)) F a :=
  normalizedPrimeToLocal_over g over a

end LocalRing

section Fibres

open AlgebraicGeometry CategoryTheory

variable {k B A : Type} [Field k] [CommRing B] [CommRing A] [IsDedekindDomain A]
  {X : Scheme.{0}} [IsIntegral X] [Algebra B A] [Algebra A X.functionField]
  [IsFractionRing A X.functionField] [Algebra B X.functionField] [IsScalarTower B A X.functionField]
  [Algebra.IsIntegral B A]

/-- Prime ideals of the affine normalization in the fiber defined by a base function. -/
abbrev normalizationPrimeFibre (A : Type) [CommRing A] [Algebra B A] (b : B) :=
  {P : PrimeSpectrum A // algebraMap B A b ∈ P.asIdeal}

/-- Reindex a fiber by the primes lying over its maximal principal ideal. -/
def primesOverEquivNormalizationPrime (A : Type) [CommRing A] [Algebra B A] (b : B)
    (maximal : (Ideal.span {b}).IsMaximal) :
    (Ideal.span {b}).primesOver A ≃ normalizationPrimeFibre A b where
  toFun P := ⟨⟨P.val,P.property.1⟩,by
    have := P.property.2
    exact (Ideal.mem_of_liesOver P.val (Ideal.span {b}) b).mp (Ideal.subset_span (Set.mem_singleton b))⟩
  invFun P := ⟨P.val.asIdeal,P.val.isPrime,⟨maximal.eq_of_le
    (P.val.asIdeal.comap_isPrime (algebraMap B A)).ne_top
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr P.property))⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Closed curve points where the base functions are regular and the chosen
base function belongs to the maximal ideal. -/
abbrev normalizationPointFibre (X : Scheme.{0}) [IsIntegral X] [Algebra B X.functionField] (b : B) :=
  {x : closedPoints X // ∃ u : B →+* X.presheaf.stalk x.val,
    (∀ z, algebraMap (X.presheaf.stalk x.val) X.functionField (u z) = algebraMap B X.functionField z) ∧
      ¬ IsUnit (u b)}

variable (b : B) (nz : algebraMap B A b ≠ 0)
local notation "Fr" => X.functionField

/-- The geometric and arithmetic points determine the same valuation subring in the common field. -/
def normalizationFibreRelated (P : normalizationPrimeFibre A b) (x : normalizationPointFibre X b) : Prop :=
  ∃ e : Localization.AtPrime P.val.asIdeal ≃+* X.presheaf.stalk x.val.val,
    ∀ z, algebraMap (X.presheaf.stalk x.val.val) (Fr) (e z) = algebraMap (Localization.AtPrime P.val.asIdeal) (Fr) z

include nz in
omit [IsDedekindDomain A] [Algebra.IsIntegral B A] in
theorem normalizedPrime_nonzero (P : normalizationPrimeFibre A b) : P.val.asIdeal ≠ ⊥ :=
  fun h ↦ nz (show algebraMap B A b ∈ (⊥ : Ideal A) from h ▸ P.property)

include nz in
/-- A regular affine coordinate at a closed point determines its unique
prime of the normalization, including the equality of embedded local rings. -/
theorem existsUnique_normalizationPrime (regular : ∀ x : closedPoints X, IsDiscreteValuationRing (X.presheaf.stalk x.val))
    (x : normalizationPointFibre X b) : ∃! P : normalizationPrimeFibre A b, normalizationFibreRelated b P x := by
  let T := X.presheaf.stalk x.val.val
  have : IsDiscreteValuationRing T := regular x.val
  obtain ⟨u,hu,un⟩ := x.property
  let : Algebra B T := u.toAlgebra
  have : IsScalarTower B T (Fr) := IsScalarTower.of_algebraMap_eq fun z ↦ (hu z).symm
  obtain ⟨g,hg,_⟩ := integralCoordinate_existsUnique_map (B := B) (A := A) (T := T) (F := (Fr))
  let Q := (IsLocalRing.maximalIdeal T).comap g
  have gb (z : B) : g (algebraMap B A z) = u z := by
    apply IsFractionRing.injective T (Fr)
    rw [hg,← IsScalarTower.algebraMap_apply,hu]
  have qmem : algebraMap B A b ∈ Q := by
    change ¬ IsUnit (g (algebraMap B A b))
    rwa [gb]
  let P : normalizationPrimeFibre A b := ⟨⟨Q,inferInstanceAs Q.IsPrime⟩,qmem⟩
  have nQ := normalizedPrime_nonzero b nz P
  refine ⟨P,⟨normalizedPrimeLocalEquiv g hg nQ,normalizedPrimeLocalEquiv_over g hg nQ⟩,?_⟩
  rintro V ⟨e,he⟩
  apply Subtype.ext
  apply PrimeSpectrum.ext
  ext a
  have ge : e (algebraMap A (Localization.AtPrime V.val.asIdeal) a) = g a := by
    apply IsFractionRing.injective T (Fr)
    rw [he,hg,← IsScalarTower.algebraMap_apply]
  change a ∈ V.val.asIdeal ↔ ¬ IsUnit (g a)
  rw [← ge,isUnit_map_iff e]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime V.val.asIdeal) V.val.asIdeal a).symm

variable (f : X ⟶ Spec (.of k)) [IsProper f] [X.IsSeparated] (kToB : k →+* B)
  (scalars : (algebraMap B X.functionField).comp kToB = (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ f)).hom)
  (dim : topologicalKrullDim X = 1)
  (regular : ∀ x : closedPoints X, IsDiscreteValuationRing (X.presheaf.stalk x.val))

include scalars nz dim regular in
omit [Algebra.IsIntegral B A] in
/-- Conversely every prime in the fiber has a unique closed center,
and its affine local ring is the local ring of that center inside the function field. -/
theorem existsUnique_normalizationPoint (P : normalizationPrimeFibre A b) :
    ∃! x : normalizationPointFibre X b, normalizationFibreRelated b P x := by
  let L := Localization.AtPrime P.val.asIdeal
  have : IsDiscreteValuationRing L := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A
    (normalizedPrime_nonzero b nz P) _
  let scal : k →+* L := (algebraMap A L).comp ((algebraMap B A).comp kToB)
  have over : (algebraMap L (Fr)).comp scal = (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ f)).hom := by
    rw [← scalars]
    ext z
    change algebraMap L (Fr) (algebraMap A L (algebraMap B A (kToB z))) = _
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
    rfl
  obtain ⟨y,⟨e,he⟩,uniq⟩ := properCurve_uniqueDVRCenter L f (Spec.map (CommRingCat.ofHom scal)) dim
    (fun z hz ↦ by have := regular ⟨z,hz⟩; infer_instance) (curveValuationSquare_of_scalarMap L f scal over)
  let T := X.presheaf.stalk y.val
  have inv (z : L) : algebraMap T (Fr) (e.symm z) = algebraMap L (Fr) z := by
    rw [← he,e.apply_symm_apply]
  let u : B →+* T := e.symm.toRingHom.comp ((algebraMap A L).comp (algebraMap B A))
  have norm (z : B) : algebraMap T (Fr) (u z) = algebraMap B (Fr) z := by
    change algebraMap T (Fr) (e.symm _) = _
    rw [inv,RingHom.comp_apply,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  have point : ¬ IsUnit (u b) := by
    change ¬ IsUnit (e.symm (algebraMap A L (algebraMap B A b)))
    rw [isUnit_map_iff e.symm]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L P.val.asIdeal _).mpr P.property
  let x : normalizationPointFibre X b := ⟨y,u,norm,point⟩
  refine ⟨x,⟨e.symm,inv⟩,?_⟩
  rintro z ⟨v,hv⟩
  apply Subtype.ext
  apply uniq z.val
  exact ⟨v.symm,fun t ↦ by rw [← hv,v.apply_symm_apply]⟩

/-- The normalization primes in an affine fiber and the regular closed points
of the proper curve in that fiber are in bijection. -/
def normalizedCurveFibreEquiv : normalizationPrimeFibre A b ≃ normalizationPointFibre X b :=
  Equiv.ofBijective (fun P ↦ (existsUnique_normalizationPoint b nz f kToB scalars dim regular P).exists.choose) (by
    constructor
    · intro P Q eq
      have hP := (existsUnique_normalizationPoint b nz f kToB scalars dim regular P).exists.choose_spec
      have hQ := (existsUnique_normalizationPoint b nz f kToB scalars dim regular Q).exists.choose_spec
      dsimp only at eq
      rw [eq] at hP
      exact (existsUnique_normalizationPrime b nz regular _).unique hP hQ
    · intro x
      obtain ⟨P,hP,_⟩ := existsUnique_normalizationPrime b nz regular x
      refine ⟨P,(existsUnique_normalizationPoint b nz f kToB scalars dim regular P).unique ?_ hP⟩
      exact (existsUnique_normalizationPoint b nz f kToB scalars dim regular P).exists.choose_spec)

theorem normalizedCurveFibreEquiv_related (P : normalizationPrimeFibre A b) :
    normalizationFibreRelated b P (normalizedCurveFibreEquiv b nz f kToB scalars dim regular P) :=
  (existsUnique_normalizationPoint b nz f kToB scalars dim regular P).exists.choose_spec

/-- The ordinary local order at the point corresponding to a normalization
prime equals the normalized order in the localized normalization. -/
theorem normalizedCurveFibreEquiv_order (P : normalizationPrimeFibre A b) (a : Additive X.functionFieldˣ) :
    let L := Localization.AtPrime P.val.asIdeal
    let x := normalizedCurveFibreEquiv b nz f kToB scalars dim regular P
    let _ : IsDiscreteValuationRing L := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A
      (normalizedPrime_nonzero b nz P) L
    let _ : IsDiscreteValuationRing (X.presheaf.stalk x.val.val) := regular x.val
    cartierLocalOrder L X.functionField a = cartierLocalOrder (X.presheaf.stalk x.val.val) X.functionField a := by
  let L := Localization.AtPrime P.val.asIdeal
  let x := normalizedCurveFibreEquiv b nz f kToB scalars dim regular P
  have : IsDiscreteValuationRing L := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A
    (normalizedPrime_nonzero b nz P) L
  have := regular x.val
  obtain ⟨e,he⟩ := normalizedCurveFibreEquiv_related b nz f kToB scalars dim regular P
  exact dvrOrder_eq_of_commonFieldEquiv e he a

end Fibres
end DimensionGrowth.EtaleCompactSections
