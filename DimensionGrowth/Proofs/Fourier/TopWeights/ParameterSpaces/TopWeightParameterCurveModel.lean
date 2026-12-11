/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightParameterCurveMapDescent
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightParameterCurveNormalization
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitAffineChartBaseChange
public import Mathlib.RingTheory.Etale.Descent

/-! Smoothness, dimension and geometric integrality of the common
field model of the marked affine parameter curve. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Algebra.TensorProduct
open scoped TensorProduct
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A marked affine model of a smooth integral geometric curve is
already smooth of relative dimension one and geometrically integral
over its field of definition. -/
theorem parameterCurveModel_smoothGeometricallyIntegral {K Ω : Type} [Field K] [Field Ω]
    [Algebra K Ω] [Algebra.IsAlgebraic K Ω] {B A : Type} [CommRing B] [CommRing A]
    [Algebra K B] [Algebra.FiniteType K B] [Algebra Ω A] [Algebra.Smooth Ω A] [IsDomain A]
    (e : Ω ⊗[K] B ≃ₐ[Ω] A) (dim : ringKrullDim A=1) (a : B →ₐ[K] K) :
    SmoothOfRelativeDimension 1 (Spec.algebraMap K B) ∧ GeometricallyIntegral (Spec.algebraMap K B) := by
  let inc := includeRight (R:=K) (A:=Ω) (B:=B)
  have inj : Function.Injective inc := includeRight_injective (algebraMap K Ω).injective
  have : IsDomain B := (e.injective.comp inj).isDomain (e.toRingHom.comp inc.toRingHom)
  have : Algebra.Smooth Ω (Ω ⊗[K] B) := Algebra.Smooth.of_equiv e.symm
  have : Algebra.Smooth K B := Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat Ω
  have : Smooth (Spec.algebraMap K B) := (HasRingHomProperty.Spec_iff (P:=@Smooth)).mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  have : IsVariety K (Spec.algebraMap K B) := {}
  have : Algebra.IsIntegral K Ω := Algebra.IsAlgebraic.isIntegral
  have : FaithfulSMul B (B ⊗[K] Ω) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (includeLeft_injective (S:=K) (A:=B) (algebraMap K Ω).injective)
  let swap := (Algebra.TensorProduct.comm K B Ω).toRingEquiv.trans e.toRingEquiv
  have dimB : ringKrullDim B=1 := (dimension_eq_of_integral_extension (R:=B) (A:=B ⊗[K] Ω)).symm.trans
    ((ringKrullDim_eq_of_ringEquiv swap).trans dim)
  have : IsCurve K (Spec.algebraMap K B) := { topologicalKrullDim_eq_one := (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim B).trans dimB }
  let point := Spec.map (CommRingCat.ofHom a.toRingHom)
  have base : point ≫ Spec.algebraMap K B = 𝟙 _ := by
    rw [←Spec.map_comp,←CommRingCat.ofHom_comp]
    exact (congrArg (fun d : K →+* K ↦ Spec.map (CommRingCat.ofHom d)) (RingHom.ext a.commutes)).trans (Spec.map_id _)
  have : GeometricallyIrreducible (Spec.algebraMap K B) := Stacks.RigidifiedPicard.geometricallyIrreducible_of_isCurve_of_section K _ point base
  exact ⟨Stacks.RigidifiedPicard.smoothOfRelativeDimension_one_of_isCurve K _,
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _⟩

end DimensionGrowth
