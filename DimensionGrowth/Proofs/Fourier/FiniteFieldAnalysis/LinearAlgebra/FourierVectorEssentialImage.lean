/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorOrientationSquare
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOrientationInverse
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierBoundedConstructible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleLocallyFreeTensor
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.KernelSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ThickeningInvariance

/-! Essential surjectivity of the normalized finite Fourier transform on
bounded constructible complexes over the original field. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory Sheaf.braidedCategory
  isMonoidal_W_etaleModules etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
local instance (Λ : Type) [CommRing Λ] (X : Scheme.{0}) :
    HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) := hasSheafifyEtale X Λ
variable (k : Type) [Field k] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "A" => MvPolynomial (Fin m) k
local notation "V" => Spec (.of (A))
local notation "Sh" => EtaleModules.{0,0} Λ (V)
local notation "v" => vectorNegation k m
local notation "P" => vectorBoundedConstructible k m Λ
local notation "H" i => DerivedCategory.Plus.homologyFunctor (Sh) i
local notation "pull" => etaleModuleDerivedInverseImagePlus.{0,0} Λ (v)
local notation "push" => etaleModuleDerivedDirectImage.{0,0} Λ (v)

/-- Direct image after inverse image along vector negation is the identity
on bounded-below complexes. -/
def negationPullPushIso : (pull) ⋙ (push) ≅ 𝟭 _ := by
  let I := etaleModuleInverseImage.{0,0} Λ (v)
  let D := etaleModuleDirectImage.{0,0} Λ (v)
  have : UniversalHomeomorphism (v) :=
    (universalHomeomorphism_iff_integral_universallyInjective_surjective (v)).mpr
      ⟨inferInstance,inferInstance,⟨(Scheme.homeoOfIso (asIso (v))).surjective⟩⟩
  have := isEquivalence_etaleModuleDirectImage_of_universalHomeomorphism.{0,0} Λ (v)
  let adj := etaleModuleInverseImageAdj.{0,0} Λ (v)
  have := adj.isEquivalence_left_of_isEquivalence_right
  exact Functor.isoWhiskerLeft (pull) D.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus ≪≫
    Stacks.DerivedFunctor.mapDerivedCategoryPlusCompIso I D ≪≫
    Stacks.DerivedFunctor.mapDerivedCategoryPlusNatIso (asIso adj.unit).symm ≪≫ Functor.mapDerivedCategoryPlusIdIso

private theorem inverseOrientationInput (M : DerivedCategory.Plus (Sh)) (hM : (P) M)
    (D : (Sh)) (free : IsLocallyFreeEtaleModule Λ D) :
    (P) ((etaleModuleDerivedTensorRight Λ D (isExactTensorRight_of_isLocallyFreeEtaleModule free)).obj ((pull).obj M)) := by
  obtain ⟨⟨⟨a,lo⟩,⟨b,hi⟩⟩,co⟩ := hM
  let U := etaleModuleInverseImage.{0,0} Λ (v)
  let T := tensorRight D
  let K := (pull).obj M
  let ex := isExactTensorRight_of_isLocallyFreeEtaleModule free
  have := ex.1
  have := ex.2.1
  have := ex.2.2
  let G := etaleModuleDerivedTensorRight Λ D ex
  let e (q : ℤ) : T.obj (U.obj ((H q).obj M)) ≅ (H q).obj (G.obj K) :=
    T.mapIso (etaleModuleInverseImageHomologyIso Λ (v) M q) ≪≫
    ((Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso T q).app K).symm ≪≫
    (H q).mapIso ((Stacks.DerivedFunctor.exactMapDerivedCategoryPlusIso T).app K).symm
  exact ⟨⟨⟨a,fun q h ↦ ((U ⋙ T).map_isZero (lo q h)).of_iso (e q).symm⟩,
    ⟨b,fun q h ↦ ((U ⋙ T).map_isZero (hi q h)).of_iso (e q).symm⟩⟩,
    fun q ↦ (IsConstructibleEtaleModule Λ).prop_of_iso (e q)
      (isConstructibleEtaleModule_tensor_of_isLocallyFreeEtaleModule Λ (constructible_inverseImage (v) _ (co q)) free)⟩

variable [Fintype k] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
local notation "F" => boundedConstructibleVectorTransform k m Λ ψ B o j

/-- Every bounded constructible target has a bounded constructible preimage
under one normalized finite-coefficient Fourier transform. -/
theorem boundedConstructibleVectorTransform_essSurj (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (sum : ∑ x : k, ψ x = 0) (unit : IsUnit (Fintype.card k : Λ)) : (F).EssSurj := by
  constructor
  intro Y
  obtain ⟨D,fd,⟨inv⟩⟩ := orientation_inverse k Λ (A) jl unit m
  let ed := isExactTensorRight_of_isLocallyFreeEtaleModule fd
  let el := isExactTensorRight_of_isLocallyFreeEtaleModule
    (orientationTwist_locallyFree k Λ (A) jl unit m _ (isLocallyFreeEtaleModule_tensorUnit Λ (V)))
  let M := (etaleModuleDerivedTensorRight Λ D ed).obj ((pull).obj Y.obj)
  have hc := inverseOrientationInput k m Λ Y.obj Y.property D fd
  let X : (P).FullSubcategory := ⟨M,hc⟩
  obtain ⟨⟨⟨a,lo⟩,⟨b,hi⟩⟩,co⟩ := hc
  let h := (b-a).toNat
  have lower : M.IsGE a := (DerivedCategory.Plus.isGE_iff ..).mpr lo
  have upper : M.IsLE (a+h) := (DerivedCategory.Plus.isLE_iff ..).mpr fun q hq ↦ hi q (by dsimp [h] at hq; omega)
  let square := (normalizedVectorSquare_orientation k m ψ B o j jl sum unit M a h lower upper (fun i _ _ ↦ co i)).some
  let cancel := etaleModuleDerivedTensorRightTensorIso Λ ed el ≪≫
    etaleModuleDerivedTensorRightUnitIso Λ ((β_ _ _) ≪≫ inv) _
  exact ⟨(F).obj X,⟨(P).isoMk (square ≪≫ (push).mapIso (cancel.app ((pull).obj Y.obj)) ≪≫
    (negationPullPushIso k m Λ).app Y.obj)⟩⟩

end DimensionGrowth.Fourier
