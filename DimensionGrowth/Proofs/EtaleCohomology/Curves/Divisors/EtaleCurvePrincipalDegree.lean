/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveNormalizationCenters
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveNormalizedFibres
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurvePolynomialFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierOrdinaryDivisor

/-! The product formula for the function field of a proper regular geometric
curve, and the resulting degree on its cohomological Picard group. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]
  (f : C ⟶ Spec (.of k)) [IsProper f] (dim : topologicalKrullDim C = 1)
  (regular : ∀ x : closedPoints C, IsDiscreteValuationRing (C.presheaf.stalk x.val))

include regular in
/-- The zero fibre of a translated polynomial coordinate has degree equal
to the rank of the affine normalization. The multiplicity at each point
is computed in its original Zariski stalk. -/
theorem ordinaryNormalizedFibre_degree (A : Type) [CommRing A] [IsDedekindDomain A]
    [Algebra (Polynomial k) C.functionField] [Algebra (Polynomial k) A] [Algebra A C.functionField]
    [IsScalarTower (Polynomial k) A C.functionField] [IsFractionRing A C.functionField]
    [Module.Finite (Polynomial k) A] [Module.Flat (Polynomial k) A]
    (base : ∀ c, algebraMap (Polynomial k) C.functionField (Polynomial.C c) = EtaleField.functionFieldConstants f c)
    (c : k) [Fintype ((rationalParameterIdeal c).primesOver A)]
    (a : Additive C.functionFieldˣ)
    (eq : a.toMul.val = algebraMap (Polynomial k) C.functionField (X - Polynomial.C c)) :
    WeilDivisor.degree (ordinaryClosedPrincipalDivisor C dim a)⁺ = (Module.finrank (Polynomial k) A : ℤ) := by
  let φ := algebraMap (Polynomial k) C.functionField
  let s := X - Polynomial.C c
  have nz : algebraMap (Polynomial k) A s ≠ 0 := by
    intro h
    apply a.toMul.ne_zero
    rw [eq, IsScalarTower.algebraMap_apply (Polynomial k) A C.functionField, show algebraMap _ A (X - Polynomial.C c) = 0 from h, map_zero]
  have scalars : φ.comp Polynomial.C = (Spec.preimage (C.fromSpecStalk (genericPoint C) ≫ f)).hom :=
    (RingHom.ext base).trans (functionFieldConstants_eq_genericPreimage f)
  have : C.IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from f]
    infer_instance⟩
  let i := primesOverEquivNormalizationPrime A s (rationalParameterIdeal_isMaximal c)
  let j := normalizedCurveFibreEquiv (A := A) s nz f Polynomial.C scalars dim regular
  have val : a.toMul.val = φ X - EtaleField.functionFieldConstants f c := eq.trans ((map_sub φ _ _).trans (congrArg (φ X - ·) (base c)))
  have nc := sub_ne_zero.mp (val ▸ a.toMul.ne_zero)
  let e : (rationalParameterIdeal c).primesOver A ≃ {x : closedPoints C // 0 < C.ord a.toMul.val x.val} :=
    (i.trans j).trans (Equiv.subtypeEquivRight (fun x ↦ by
      let := regular x
      rw [val]
      exact curvePolynomialFibre_iff f x.val (φ X) c nc φ base rfl))
  apply ordinaryZeroFibre_degree dim s (p := rationalParameterIdeal c) (S := A) rfl a e
  intro q
  let P := i q
  let x := j P
  let L := Localization.AtPrime P.val.asIdeal
  have : IsDiscreteValuationRing L := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A
    (normalizedPrime_nonzero s nz P) L
  have := regular x.val
  have ord := normalizedCurveFibreEquiv_order s nz f Polynomial.C scalars dim regular P a
  have hx : Order.coheight x.val.val = 1 := (curveClosedEquivCodimensionOne dim x.val).property
  change (C.ord a.toMul.val x.val.val).toNat = (Ring.ord L (algebraMap (Polynomial k) L s)).toNat
  rw [C.ord_eq_unzero_ordHom hx a.toMul.ne_zero,WithZero.toAdd_unzero_eq_log]
  change (cartierLocalOrder (C.presheaf.stalk x.val.val) C.functionField a).toNat = _
  change cartierLocalOrder L C.functionField a = cartierLocalOrder (C.presheaf.stalk x.val.val) C.functionField a at ord
  rw [← ord]
  apply cartierLocalOrder_of_regular
  calc
    a.toMul.val = algebraMap (Polynomial k) C.functionField s := eq
    _ = algebraMap L C.functionField (algebraMap A L (algebraMap (Polynomial k) A s)) := by
      rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
    _ = _ := congrArg (algebraMap L C.functionField) (IsScalarTower.algebraMap_apply (Polynomial k) A L s).symm

include f regular in
/-- On a proper integral geometric curve with regular closed stalks, the
total order of each rational unit vanishes, including in positive characteristic. -/
theorem properCurve_principalDivisor_degree (a : Additive C.functionFieldˣ) :
    WeilDivisor.degree (ordinaryClosedPrincipalDivisor C dim a) = 0 := by
  classical
  by_cases constant : a.toMul.val ∈ Set.range (EtaleField.functionFieldConstants f)
  · rw [ordinaryClosedPrincipalDivisor_constant f dim a constant,map_zero]
  let := (EtaleField.functionFieldConstants f).toAlgebra
  let t := curveDivisorParameter a.toMul.val
  have one : a.toMul.val ≠ 1 := fun h ↦ constant ⟨1,(map_one _).trans h.symm⟩
  obtain ⟨g,hg,fin⟩ := geometricCurve_rationalParameterMap f dim t (curveDivisorParameter_transcendental constant)
  let := g.toRingHom.toAlgebra
  let φ := g.toRingHom.comp (algebraMap (Polynomial k) (RatFunc k))
  let := φ.toAlgebra
  have : IsScalarTower (Polynomial k) (RatFunc k) C.functionField := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional (RatFunc k) C.functionField := fin
  let A := integralClosure (Polynomial k) C.functionField
  have : Module.Finite (Polynomial k) A := finite_polynomial_normalization_of_perfect k C.functionField
  have : IsDedekindDomain A := polynomialNormalization_dedekind k C.functionField
  have : Module.Flat (Polynomial k) A := polynomialNormalization_flat k C.functionField
  have : IsFractionRing A C.functionField :=
    IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial k) (RatFunc k) C.functionField A
  have base (c : k) : φ (Polynomial.C c) = EtaleField.functionFieldConstants f c := by
    change g (algebraMap (Polynomial k) (RatFunc k) (Polynomial.C c)) = _
    rw [RatFunc.algebraMap_C]
    exact g.commutes c
  have param : φ X = t := by
    change g (algebraMap (Polynomial k) (RatFunc k) X) = t
    rwa [RatFunc.algebraMap_X]
  have u0 : t ≠ 0 := div_ne_zero a.toMul.ne_zero (sub_ne_zero.mpr one)
  have u1 : t - 1 ≠ 0 := (curveDivisorParameter_sub_one one) ▸ inv_ne_zero (sub_ne_zero.mpr one)
  let u := Additive.ofMul (Units.mk0 t u0)
  let v := Additive.ofMul (Units.mk0 (t-1) u1)
  have z := ordinaryNormalizedFibre_degree f dim regular A base 0 u (by
    change t = φ (X - Polynomial.C 0)
    rw [map_sub,base,param,map_zero,sub_zero])
  have o := ordinaryNormalizedFibre_degree f dim regular A base 1 v (by
    change t-1 = φ (X - Polynomial.C 1)
    rw [map_sub,base,param,map_one])
  rw [ordinaryClosedPrincipalDivisor_eq_fibreDifference dim regular a one,map_sub,z,o,sub_self]


section Smooth
variable [SmoothOfRelativeDimension 1 f]
local notation "D" => (etaleCartierSequence C).X₃
local notation "deg" => WeilDivisor.degree.comp (smoothCurveCartierWeilEquiv f dim).toAddMonoidHom

/-- The actual étale principal Cartier divisor of a rational unit has degree zero. -/
theorem smoothProperCartier_principal_degree (a : Additive C.functionFieldˣ) :
    WeilDivisor.degree (smoothCurveCartierWeilEquiv f dim (principalEtaleCartierDivisor C a)) = 0 := by
  rw [smoothCurveCartierWeilEquiv_principalDivisor]
  exact properCurve_principalDivisor_degree f dim (fun x ↦ smoothCartier_closedPointDVR f x.val x.property) a

/-- The integral degree on the full small étale Picard group of a smooth
proper integral curve over an algebraically closed field. -/
def smoothProperEtalePicardDegree : Sheaf.H.{0} (etaleUnits C) 1 →+ ℤ :=
  etaleCartierPicardDegree C (EtaleField.etaleUnits_H1_subsingleton C.functionField)
    deg (smoothProperCartier_principal_degree f dim)

/-- The degree of the class of an étale Cartier divisor is the sum of its
normalized ordinary closed-point coefficients. -/
theorem smoothProperEtalePicardDegree_class (d : Sheaf.H.{0} D 0) :
    smoothProperEtalePicardDegree f dim (Sheaf.H.δ (etaleCartierSequence_shortExact C) 0 1 rfl d) =
      WeilDivisor.degree (smoothCurveCartierWeilEquiv f dim d) :=
  etaleCartierPicardDegree_class C _ _ _ d

theorem smoothProperEtalePicardDegree_surjective : Function.Surjective (smoothProperEtalePicardDegree f dim) := by
  intro n
  obtain ⟨d,hd⟩ := smoothCurveCartierDegree_surjective f dim n
  exact ⟨_,(smoothProperEtalePicardDegree_class f dim d).trans hd⟩
end Smooth

end DimensionGrowth.EtaleCompactSections
