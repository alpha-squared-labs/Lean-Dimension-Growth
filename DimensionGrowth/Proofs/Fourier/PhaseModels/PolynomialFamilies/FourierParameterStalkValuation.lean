/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalCharacterConductor
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalCharacterConductor
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedRiemannHurwitz
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Families.FourierCurveGenericPoint
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierReducedPoleDVRIndex
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.RingTheory.Valuation.Surjective

/-! Transport of the normalized geometric valuation and least Artin–Schreier
pole order through the affine coordinate of the projective parameter line. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory IsDedekindDomain Polynomial
open scoped WithZero
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine FixedSquareEllipticOpen
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem reducedPoleOrder_comap_equiv {F N : Type} [Field F] [Field N] (e : F ≃+* N)
    (v : Valuation N ℤᵐ⁰) (p : ℕ) (f : F) :
    reducedPoleOrder (v.comap e.toRingHom) p f = reducedPoleOrder v p (e f) := by
  unfold reducedPoleOrder
  congr 1
  ext j
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨e b,by simp [Valuation.ord_def,Valuation.comap_apply]⟩
  · rintro ⟨b,rfl⟩
    exact ⟨e.symm b,by simp [Valuation.ord_def,Valuation.comap_apply]⟩

variable (K : Type) [Field K]
local notation "A" => CommRingCat.of K[X]
local notation "Y" => binaryProjectiveLine K
local notation "i" => parameterLineChart K
local instance : IsIntegral (Y) := lineIntegral K
local instance : IsDominant (i) := Stacks.Chow.isDominant_of_isOpenImmersion _
local instance : IsDomain (A) := inferInstanceAs (IsDomain K[X])
local notation "E" => IsLocalization.algEquiv (nonZeroDivisors (A)) (Spec (A)).functionField (RatFunc K)
local notation "T" => ((asIso (i).functionFieldMap).commRingCatIsoToRingEquiv.trans (E).toRingEquiv)

/-- At every affine prime of height one, the standard projective chart
carries the local ring into precisely the corresponding rational valuation ring. -/
theorem parameterChart_stalk_integral_iff (q : HeightOneSpectrum K[X])
    (x : Spec (A)) (hx : x.asIdeal = q.asIdeal) (z : (Y).functionField) :
    (∃ a : (Y).presheaf.stalk ((i) x), algebraMap _ (Y).functionField a = z) ↔
      q.valuation (RatFunc K) ((T) z) ≤ 1 := by
  have eqx : x = (⟨q.asIdeal, q.isPrime⟩ : PrimeSpectrum K[X]) := PrimeSpectrum.ext hx
  subst x
  let x : PrimeSpectrum K[X] := ⟨q.asIdeal,q.isPrime⟩
  let Q := q.valuationSubringAtPrime (RatFunc K)
  let e₀ := (Spec.stalkIso (A) x).commRingCatIsoToRingEquiv
  have : IsLocalization x.asIdeal.primeCompl Q := inferInstanceAs (IsLocalization q.asIdeal.primeCompl Q)
  let e₁ := IsLocalization.algEquiv x.asIdeal.primeCompl (Localization.AtPrime x.asIdeal) Q
  let e₂ := (asIso ((i).stalkMap x)).commRingCatIsoToRingEquiv
  have eq' : (((E).toRingHom.comp (algebraMap ((Spec (A)).presheaf.stalk x)
      (Spec (A)).functionField)).comp e₀.symm.toRingHom) =
      (algebraMap Q (RatFunc K)).comp e₁.toRingHom := by
    apply IsLocalization.ringHom_ext x.asIdeal.primeCompl
    apply RingHom.ext
    intro r
    change (E) (algebraMap _ (Spec (A)).functionField (e₀.symm (algebraMap K[X] _ r))) =
      algebraMap Q (RatFunc K) (e₁ (algebraMap K[X] _ r))
    rw [e₁.commutes,←IsScalarTower.algebraMap_apply]
    change (E) (algebraMap _ (Spec (A)).functionField ((Spec.stalkIso (A) x).inv
      (algebraMap K[X] _ r))) = _
    have hh := ConcreteCategory.congr_hom (Spec.algebraMap_stalkIso_inv (R := A) x) r
    change (Spec.stalkIso (A) x).inv (algebraMap K[X] _ r) =
      (Spec (A)).presheaf.germ ⊤ x trivial ((Scheme.ΓSpecIso (A)).inv r) at hh
    rw [hh,Scheme.algebraMap_germ_eq_germToFunctionField]
    exact (E).commutes r
  let e := (e₂.trans e₀).trans e₁.toRingEquiv
  have comm (a : (Y).presheaf.stalk ((i) x)) : (T) (algebraMap _ (Y).functionField a) = (e a : RatFunc K) := by
    change (E) ((i).functionFieldMap (algebraMap _ (Y).functionField a)) = _
    rw [(i).functionFieldMap_algebraMap_stalk]
    change _ = algebraMap Q (RatFunc K) (e₁ (e₀ (((i).stalkMap x) a)))
    have h := RingHom.congr_fun eq' (e₀ (((i).stalkMap x) a))
    change (E) (algebraMap ((Spec (A)).presheaf.stalk x) (Spec (A)).functionField
      (e₀.symm (e₀ (((i).stalkMap x) a)))) = algebraMap Q (RatFunc K)
        (e₁ (e₀ (((i).stalkMap x) a))) at h
    rwa [e₀.symm_apply_apply] at h
  change _ ↔ (T) z ∈ (q.valuation (RatFunc K)).valuationSubring
  rw [←q.valuationSubringAtPrime_eq_valuationSubring]
  constructor
  · rintro ⟨a,rfl⟩
    rw [comm]
    exact (e a).property
  · intro h
    let a : Q := ⟨(T) z,h⟩
    refine ⟨e.symm a,(T).injective ?_⟩
    rw [comm,e.apply_symm_apply]

/-- Normalized valuations are equal as functions after applying the projective chart coordinate. -/
theorem parameterChart_normalizedValuation (q : HeightOneSpectrum K[X])
    (x : Spec (A)) (hx : x.asIdeal = q.asIdeal) [IsDiscreteValuationRing ((Y).presheaf.stalk ((i) x))] :
    (IsDiscreteValuationRing.maximalIdeal ((Y).presheaf.stalk ((i) x))).valuation (Y).functionField =
      (q.valuation (RatFunc K)).comap (T).toRingHom := by
  let v := (IsDiscreteValuationRing.maximalIdeal ((Y).presheaf.stalk ((i) x))).valuation (Y).functionField
  apply Valuation.eq_of_isEquiv_of_surjective
  · exact (IsDiscreteValuationRing.maximalIdeal ((Y).presheaf.stalk ((i) x))).valuation_surjective _
  · intro b
    obtain ⟨a,ha⟩ := q.valuation_surjective (RatFunc K) b
    refine ⟨(T).symm a,?_⟩
    change q.valuation (RatFunc K) ((T) ((T).symm a)) = b
    rwa [(T).apply_symm_apply]
  apply Valuation.isEquiv_iff_val_le_one.mpr
  intro z
  refine Iff.trans ⟨IsDiscreteValuationRing.exists_lift_of_le_one,?_⟩
    (parameterChart_stalk_integral_iff K q x hx z)
  rintro ⟨a,rfl⟩
  exact HeightOneSpectrum.valuation_le_one _ _

/-- A labelled finite root in the puncture divisor uses exactly the valuation
of the original character on the same geometric projective point. -/
theorem parameterRoot_reducedPoleOrder (a : K) (p : ℕ)
    [IsDiscreteValuationRing ((Y).presheaf.stalk ((i) (parameterClosedPoint K a)))]
    (z : (Y).functionField) :
    reducedPoleOrder ((IsDiscreteValuationRing.maximalIdeal
      ((Y).presheaf.stalk ((i) (parameterClosedPoint K a)))).valuation (Y).functionField) p z =
      reducedPoleOrder (parameterPlace (affineParameterPoint a)) p ((T) z) := by
  have eq : (parameterClosedPoint K a).asIdeal = (affineParameterPrime a).asIdeal :=
    Polynomial.ker_evalRingHom a
  rw [parameterChart_normalizedValuation K _ _ eq,parameterPlace_atAffine]
  exact reducedPoleOrder_comap_equiv ..

end DimensionGrowth.Fourier
