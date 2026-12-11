/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.Perverse.SupportBounds.FourierPerverseThreeDerivedFinite
import StacksFrontier.Topology.Sheaves.Cohomology.Vanishing.NoetherianSpaces
public import DimensionGrowth.Proofs.Fourier.Perverse.CurvesAndSurfaces.FourierPerversePlaneAmbientComparison
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle
import StacksFrontier.AlgebraicGeometry.HigherDirectImage.RightDerivedPlus
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Leray
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.InverseImageNoPunctualSections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel

/-! The generic comparison is the actual derived adjunction unit on the
dense open on which the two ordinary cohomology sheaves are locally constant. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard hasSheafify_over_etaleModules_locallyConstantSections
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable (k Λ : Type) [Field k] [CommRing Λ] [Finite Λ]
local notation "V" => Spec (.of (MvPolynomial (Fin 3) k))
local notation "A₀" => EtaleModules.{0,0} Λ (V)
local notation "P" => vectorBoundedConstructible k 3 Λ
local notation "U" => vectorUpperCondition k 3 Λ 0
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (A₀) i
local notation "G" s:arg => etaleModuleForgetAb.{0,0} Λ (V) ⋙ smallEtaleStalkAb (GeometricPoint.hom s)

private theorem threeGenericMono_of_densePullbackMono (W : (V).Opens) (hne : (W : Set (V)).Nonempty)
    {A B : A₀} (a : A ⟶ B) (cA : IsConstructibleEtaleModule Λ A)
    (hm : Mono ((etaleModuleInverseImage.{0,0} Λ W.ι).map a)) :
    ∀ s : GeometricPoint (V), s.hom default = genericPoint (V) → Mono ((G s).map a) := by
  let I := etaleModuleInverseImage.{0,0} Λ W.ι
  have hz := (isZero_kernel_of_mono (I.map a)).of_iso (PreservesKernel.iso I a)
  let C : ObjectProperty (A₀) := IsConstructibleEtaleModule (X := (V)) Λ
  have : C.IsSerreClass := constructibleSerre Λ (V)
  have pc : IsConstructibleEtaleModule (X := (V)) Λ (kernel a) := C.prop_of_mono (kernel.ι a) cA
  have pt : IsPunctualEtaleModule (X := (V)) Λ (kernel a) := ⟨W.toScheme,W.ι,inferInstance,hne.to_subtype,hz⟩
  intro s hs
  let F : (A₀) ⥤ AddCommGrpCat.{1} := (G s)
  change Mono (F.map a)
  have hz0 : IsZero (F.obj (kernel a)) := (punctual_iff_genericStalks (X := (V)) Λ _ pc).mp pt s hs
  let η : F.obj (kernel a) ≅ kernel (F.map a) := PreservesKernel.iso F a
  exact (Preadditive.mono_iff_isZero_kernel (F.map a)).mpr (hz0.of_iso η.symm)


/-- The unreduced three-dimensional perverse truncation on its ordinary window,
using the actual unit K → Rj_*j^*K. Only the degree-two Ext out of H⁰ of the
upper tests and the first higher direct image of the bottom local system remain. -/
theorem threeSpacePerverseTruncation_of_denseExtTwo (K : (P).FullSubcategory)
    (ge : K.obj.IsGE (-2)) (le : K.obj.IsLE 0)
    (W : (V).Opens) (hne : (W : Set (V)).Nonempty)
    (ls : ∀ i : ℤ, -2 ≤ i → i ≤ 0 → Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ
      W.toScheme.smallEtaleTopology ((etaleModuleInverseImage.{0,0} Λ W.ι).obj ((H i).obj K.obj)))
    (ext₂ : ∀ X : (P).FullSubcategory, (U) X → Subsingleton (Abelian.Ext.{1}
      ((etaleModuleInverseImage.{0,0} Λ W.ι).obj ((H 0).obj X.obj))
      ((etaleModuleInverseImage.{0,0} Λ W.ι).obj ((H (-2:ℤ)).obj K.obj)) 2))
    (hc₁ : IsConstructibleEtaleModule Λ (((etaleModuleDirectImage.{0,0} Λ W.ι).rightDerived 1).obj
      ((etaleModuleInverseImage.{0,0} Λ W.ι).obj ((H (-2:ℤ)).obj K.obj)))) :
    (U).extensionProduct (U).rightOrthogonal K := by
  have : Nonempty W.toScheme := hne.to_subtype
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  have : IsNormal (V) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal W.toScheme := isNormal_of_smooth W.ι
  let I := etaleModuleInverseImage.{0,0} Λ W.ι
  let Rj := (etaleModuleDirectImage.{0,0} Λ W.ι).rightDerivedFunctorPlus
  let N := (etaleModuleDerivedInverseImagePlus.{0,0} Λ W.ι).obj K.obj
  let adj := (etaleModuleInverseImageAdj.{0,0} Λ W.ι).rightDerivedFunctorPlus.ofNatIsoLeft
    I.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus
  let u := adj.unit.app K.obj
  let e (n : ℤ) := (I.mapDerivedCategoryHomologyIso n).app (DerivedCategory.Plus.ι.obj K.obj)
  have geN : N.IsGE (-2) := (DerivedCategory.Plus.isGE_iff N (-2)).mpr (fun i hi ↦
    (I.map_isZero ((DerivedCategory.Plus.isGE_iff K.obj (-2)).mp ge i hi)).of_iso (e i))
  have leN : N.IsLE 0 := (DerivedCategory.Plus.isLE_iff N 0).mpr (fun i hi ↦
    (I.map_isZero ((DerivedCategory.Plus.isLE_iff K.obj 0).mp le i hi)).of_iso (e i))

  have lsN (i : ℤ) (hi : -2 ≤ i) (hi' : i ≤ 0) :=
    isLocallyConstantWith_of_iso.{0} Λ _ (e i).symm (ls i hi hi')
  let F := etaleModuleDirectImage.{0,0} Λ W.ι
  have c := vectorStratum_threeDerivedConstructible k 3 Λ W.ι N geN leN lsN
    ((IsConstructibleEtaleModule Λ).prop_of_iso ((F.rightDerived 1).mapIso (e (-2))).symm hc₁)
  apply threeSpacePerverseTruncation_of_ambientMinusTwoInjection k Λ K _ u
    (F.isGE_rightDerivedFunctorPlus_obj N (-2)) (c _ (by decide) (by decide)) (c _ (by decide) (by decide))
  · intro X up f
    let X' := (etaleModuleDerivedInverseImagePlus.{0,0} Λ W.ι).obj X.obj
    let eX (i : ℤ) := (I.mapDerivedCategoryHomologyIso i).app (DerivedCategory.Plus.ι.obj X.obj)
    have leX : X'.IsLE 0 := (DerivedCategory.Plus.isLE_iff X' 0).mpr (fun i hi ↦
      (I.map_isZero ((DerivedCategory.Plus.isLE_iff X.obj 0).mp (vectorUpperCondition_isLE k 3 Λ X 0 up)
        i hi)).of_iso (eX i))
    apply (adj.homEquiv X.obj N).symm.injective
    have zero := threeDegrees_to_lisseThreeDegrees_zero Λ X' N leX
      (fun i hi _ ↦ vectorUpper_denseOpen_punctual Λ k 3 W hne X up i (by omega)) geN leN lsN
      (Stacks.CohomologyVanishing.subsingleton_ext_of_iso_target (e (-2)).symm 2
        (Stacks.CohomologyVanishing.subsingleton_ext_of_iso_source (eX 0).symm 2 (ext₂ X up)))
    exact (zero _).trans (zero _).symm
  ·
    let a := (H (-2:ℤ)).map u
    have dm : IsSplitMono ((etaleModuleDerivedInverseImagePlus.{0,0} Λ W.ι).map u) :=
      IsSplitMono.mk' ⟨adj.counit.app N,adj.left_triangle_components K.obj⟩
    let J := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ W.toScheme) (-2)
    have : Mono (I.map a) := by
      let θ := I.mapDerivedCategoryHomologyIso (-2)
      let B := Rj.obj N
      let eB := θ.app (DerivedCategory.Plus.ι.obj B)
      let eA := θ.app (DerivedCategory.Plus.ι.obj K.obj)
      have eq : J.map ((etaleModuleDerivedInverseImagePlus.{0,0} Λ W.ι).map u) ≫ eB.hom = eA.hom ≫ I.map a := θ.hom.naturality (DerivedCategory.Plus.ι.map u)
      have : Mono (eA.hom ≫ I.map a) := by
        rw [←eq]
        exact inferInstanceAs (Mono (J.map ((etaleModuleDerivedInverseImagePlus.{0,0} Λ W.ι).map u) ≫ _))
      have fac : eA.inv ≫ (eA.hom ≫ I.map a) = I.map a := eA.inv_hom_id_assoc _
      exact fac ▸ (inferInstanceAs (Mono (eA.inv ≫ (eA.hom ≫ I.map a))))
    exact threeGenericMono_of_densePullbackMono k Λ W hne a (K.property.2 (-2)) inferInstance

end DimensionGrowth.Fourier
