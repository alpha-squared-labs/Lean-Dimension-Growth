/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupGenericFibre
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeParameterFunctionField
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeParameterFunctionField
import all TauCeti.AlgebraicGeometry.Morphisms.Dominant
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Ramification.FourierInteriorRationalConductor

/-! The function field of an arbitrary smooth compactification of the coset
cover over the original affine coordinate. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped IntermediateField nonZeroDivisors
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier EtaleCompactSections.ParameterProjectiveLine EtaleCompactSections
open Stacks.AlgebraicGeometry.ProjPolyChart Stacks.EtaleCohomology Stacks.Curves
attribute [local instance] MvPolynomial.gradedAlgebra CurveReduction.ring CurveReduction.localRing
  CurveReduction.coefficients CurveReduction.residueFinite CurveReduction.residueCharacteristic
  CurveReduction.additive CurveReduction.moduleSpace CurveReduction.free CurveReduction.finite
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem etaleMapIsOpen {X Y : Scheme.{0}} (f : X ⟶ Y) [Etale f] : IsOpenMap f := by
  obtain ⟨hflat, _, hfp⟩ := Etale.iff_flat_and_formallyUnramified.mp ‹Etale f›
  haveI : UniversallyOpen f := UniversallyOpen.of_flat f
  exact f.isOpenMap

private theorem genericPreimmersionFieldIso {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] [IsPreimmersion f] : IsIso f.functionFieldMap := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨f.functionFieldMap.hom.injective,?_⟩
  let e := Y.presheaf.stalkCongr (Inseparable.of_eq f.genericPoint_eq_of_isDominant.symm)
  unfold AlgebraicGeometry.Scheme.Hom.functionFieldMap
  exact (f.stalkMap_surjective (genericPoint X)).comp (ConcreteCategory.bijective_of_isIso e.hom).2

private theorem fieldOfGenericSpec {A : Type} [Field A] {X : Scheme.{0}} [IsIntegral X]
    (f : Spec (.of A) ⟶ X) [IsDominant f] [IsPreimmersion f] :
    ∃ e : X.functionField ≃+* A,
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.fromSpecStalk (genericPoint X) = f := by
  have := genericPreimmersionFieldIso f
  let : Algebra A (Spec (.of A)).functionField := instAlgebraCarrierFunctionFieldSpec (.of A)
  let : IsFractionRing A (Spec (.of A)).functionField := functionField_isFractionRing_of_affine (.of A)
  let v := IsLocalization.algEquiv (nonZeroDivisors A) (Spec (.of A)).functionField A
  let c := Spec.map (CommRingCat.ofHom v.toRingHom)
  let e := ((asIso f.functionFieldMap).commRingCatIsoToRingEquiv).trans v.toRingEquiv
  have eq : c ≫ (Spec (.of A)).fromSpecStalk (genericPoint _) = 𝟙 _ := by
    rw [Spec.fromSpecStalk_eq',← Spec.map_comp,← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact v.commutes
  refine ⟨e,?_⟩
  change Spec.map (f.functionFieldMap ≫ CommRingCat.ofHom v.toRingHom) ≫ _ = f
  rw [Spec.map_comp,Category.assoc,f.SpecMap_functionFieldMap_fromSpecStalk,←Category.assoc,eq,Category.id_comp]

variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
  {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
  (C : CommonConductorCover Q) (H : Subgroup (C.N ≃ₐ[RatFunc (Alg k)] C.N))
  (B : SubgroupPermutationCover D C H)
local notation "F₀" => RatFunc (Alg k)
local notation "M" => IntermediateField.fixedField H
local notation "Y" => binaryProjectiveLine (Alg k)
local notation "f₀" => puncturedLineGenericPoint (Alg k) (U := (coordinatePuncturedLine (Alg k) P).toScheme) D.u
local instance : ConnectedSpace B.cover.left := B.connected
local instance : ConnectedSpace ((𝟭 Scheme).obj B.cover.left) := B.connected
local instance : Nonempty B.cover.left := B.connected.toNonempty
local instance : IsIntegral (Y) := lineIntegral (Alg k)
local instance : IsProper (projToSpecCoeff (Alg k) 1) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff _ _
local instance : Smooth (projToSpecCoeff (Alg k) 1) := smooth_projToSpecCoeff _ _
local instance : IsCurve (Alg k) (projToSpecCoeff (Alg k) 1) := { topologicalKrullDim_eq_one := lineDimension _ }
variable (Z : CoverCompactification (Alg k) (projToSpecCoeff (Alg k) 1) D.u B.cover.hom)
local instance : IsIntegral Z.Vb := Z.isCurve.toIsVariety.toIsIntegral
local instance : IsDominant Z.fb := CoverCompactification.dominant_of_etale_cover D.u B.cover.hom Z

/-- The function field of the chosen compactification identifies with the fixed
field, compatibly with the map from the coordinate field of the projective line. -/
theorem SubgroupPermutationCover.compactFunctionField :
    ∃ e : Z.Vb.functionField ≃+* (M), ∀ a : (Y).functionField,
      e (Z.fb.functionFieldMap.hom a) = algebraMap (F₀) (M) (primeParameterFunctionFieldEquiv (Alg k) a) := by
  obtain ⟨t,sq⟩ := B.genericFixedFieldSquare D C H
  have : IsIntegral B.cover.left := isIntegral_of_isOpenImmersion Z.j
  have : Etale B.cover.hom := B.cover.prop.2
  have : IsDominant (f₀) := isDominant_iff_genericPoint_eq.mpr (puncturedLineGenericPoint_apply _ _ _)
  have : IsDominant t := @IsDominant.of_isPullback_of_isOpenMap _ _ _ _ _ _ (f₀) _ sq.flip
    (inferInstanceAs (IsDominant (f₀))) (etaleMapIsOpen B.cover.hom)
  have : IsPreimmersion t := MorphismProperty.of_isPullback (P := @IsPreimmersion) sq.flip
    (inferInstanceAs (IsPreimmersion (f₀)))
  let m := t ≫ Z.j
  obtain ⟨e,he⟩ := fieldOfGenericSpec m
  let b := primeParameterFunctionFieldEquiv (Alg k)
  have eq : m ≫ Z.fb = Spec.map (CommRingCat.ofHom (algebraMap (F₀) (M))) ≫ rationalLinePoint (Alg k) := by
    rw [show m = t ≫ Z.j from rfl,Category.assoc,Z.w,←Category.assoc,sq.w,Category.assoc,puncturedLineGenericPoint_comp]
  refine ⟨e,?_⟩
  have c : CommRingCat.ofHom (e.toRingHom.comp Z.fb.functionFieldMap.hom) =
      CommRingCat.ofHom ((algebraMap (F₀) (M)).comp b.toRingHom) := by
    apply Spec.map_injective
    apply (cancel_mono ((Y).fromSpecStalk (genericPoint (Y)))).mp
    change Spec.map (Z.fb.functionFieldMap ≫ CommRingCat.ofHom e.toRingHom) ≫ _ =
      Spec.map (CommRingCat.ofHom b.toRingHom ≫ CommRingCat.ofHom (algebraMap (F₀) (M))) ≫ _
    rw [Spec.map_comp,Spec.map_comp,Category.assoc,Z.fb.SpecMap_functionFieldMap_fromSpecStalk,
      ←Category.assoc,he,eq,Category.assoc,parameterSpecGeneric]
  exact fun a ↦ ConcreteCategory.congr_hom c a

end DimensionGrowth.Fourier
