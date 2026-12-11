/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseDenseDirectImage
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
local notation "V" => Spec (.of (MvPolynomial (Fin 2) k))
local notation "A₀" => EtaleModules.{0,0} Λ (V)
local notation "P" => vectorBoundedConstructible k 2 Λ
local notation "U" => vectorUpperCondition k 2 Λ 0
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (A₀) i
local notation "G" s:arg => etaleModuleForgetAb.{0,0} Λ (V) ⋙ smallEtaleStalkAb (GeometricPoint.hom s)

private theorem genericMono_of_densePullbackMono (W : (V).Opens) (hne : (W : Set (V)).Nonempty)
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

theorem planePerverseTruncation_of_denseDerivedBottom (K : (P).FullSubcategory)
    (ge : K.obj.IsGE (-1)) (le : K.obj.IsLE 0)
    (W : (V).Opens) (hne : (W : Set (V)).Nonempty)
    (Q R : ModuleCat.{1} Λ → Prop)
    (neg : Stacks.ConstantSheaf.IsLocallyConstantWith Λ W.toScheme.smallEtaleTopology Q
      ((etaleModuleInverseImage.{0,0} Λ W.ι).obj ((H (-1:ℤ)).obj K.obj)))
    (top : Stacks.ConstantSheaf.IsLocallyConstantWith Λ W.toScheme.smallEtaleTopology R
      ((etaleModuleInverseImage.{0,0} Λ W.ι).obj ((H 0).obj K.obj)))
    (hc : IsConstructibleEtaleModule Λ ((H (-1:ℤ)).obj
      ((etaleModuleDirectImage.{0,0} Λ W.ι).rightDerivedFunctorPlus.obj
        ((etaleModuleDerivedInverseImagePlus.{0,0} Λ W.ι).obj K.obj)))) :
    (U).extensionProduct (U).rightOrthogonal K := by
  let I := etaleModuleInverseImage.{0,0} Λ W.ι
  let Rj := (etaleModuleDirectImage.{0,0} Λ W.ι).rightDerivedFunctorPlus
  let N := (etaleModuleDerivedInverseImagePlus.{0,0} Λ W.ι).obj K.obj
  let adj := (etaleModuleInverseImageAdj.{0,0} Λ W.ι).rightDerivedFunctorPlus.ofNatIsoLeft
    I.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus
  let u := adj.unit.app K.obj
  let e (n : ℤ) := (I.mapDerivedCategoryHomologyIso n).app (DerivedCategory.Plus.ι.obj K.obj)
  have geN : N.IsGE (-1) := (DerivedCategory.Plus.isGE_iff N (-1)).mpr (fun i hi ↦
    (I.map_isZero ((DerivedCategory.Plus.isGE_iff K.obj (-1)).mp ge i hi)).of_iso (e i))
  have leN : N.IsLE 0 := (DerivedCategory.Plus.isLE_iff N 0).mpr (fun i hi ↦
    (I.map_isZero ((DerivedCategory.Plus.isLE_iff K.obj 0).mp le i hi)).of_iso (e i))
  have c := isLocallyConstantWith_of_iso.{0} Λ Q (e (-1)).symm neg
  have d := isLocallyConstantWith_of_iso.{0} Λ R (e 0).symm top
  apply planePerverseTruncation_of_ambientGenericInjection k Λ K _ u
    ((etaleModuleDirectImage.{0,0} Λ W.ι).isGE_rightDerivedFunctorPlus_obj N (-1)) hc
    (fun X hx ↦ vectorUpper_to_denseDerivedDirectImage_zero Λ k 2 (by decide) W hne N geN leN Q R c d X hx)
  let a := (H (-1:ℤ)).map u
  have dm : IsSplitMono ((etaleModuleDerivedInverseImagePlus.{0,0} Λ W.ι).map u) :=
    IsSplitMono.mk' ⟨adj.counit.app N,adj.left_triangle_components K.obj⟩
  let J := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ W.toScheme) (-1)
  have : Mono (I.map a) := by
    let θ := I.mapDerivedCategoryHomologyIso (-1)
    let B := Rj.obj N
    let eB := θ.app (DerivedCategory.Plus.ι.obj B)
    let eA := θ.app (DerivedCategory.Plus.ι.obj K.obj)
    have eq : J.map ((etaleModuleDerivedInverseImagePlus.{0,0} Λ W.ι).map u) ≫ eB.hom = eA.hom ≫ I.map a := θ.hom.naturality (DerivedCategory.Plus.ι.map u)
    have : Mono (eA.hom ≫ I.map a) := by
      rw [←eq]
      exact inferInstanceAs (Mono (J.map ((etaleModuleDerivedInverseImagePlus.{0,0} Λ W.ι).map u) ≫ _))
    have fac : eA.inv ≫ (eA.hom ≫ I.map a) = I.map a := eA.inv_hom_id_assoc _
    exact fac ▸ (inferInstanceAs (Mono (eA.inv ≫ (eA.hom ≫ I.map a))))
  exact genericMono_of_densePullbackMono k Λ W hne a (K.property.2 (-1)) inferInstance

omit [Finite Λ] in
/-- For a true two-degree complex on an open, the bottom cohomology
of the derived direct image is the ordinary direct image of the bottom sheaf. -/
theorem denseDerivedBottom_iso (W : (V).Opens) (N : DerivedCategory.Plus (EtaleModules.{0,0} Λ W.toScheme))
    (ge : N.IsGE (-1)) (le : N.IsLE 0) :
    Nonempty (((H (-1:ℤ)).obj ((etaleModuleDirectImage.{0,0} Λ W.ι).rightDerivedFunctorPlus.obj N)) ≅
      (etaleModuleDirectImage.{0,0} Λ W.ι).obj ((DerivedCategory.Plus.homologyFunctor _ (-1)).obj N)) := by
  let F := etaleModuleDirectImage.{0,0} Λ W.ι
  have : N.IsLE (-1+1) := by simpa using le
  obtain ⟨M,Z,i,p,b,dist,⟨eM⟩,_⟩ :=
    Stacks.DerivedCategoryPlus.exists_distTriang_singleFunctor_of_isGE_of_isLE N (-1)
  let T := Triangle.mk i p b
  let E := F.rightDerivedFunctorPlus.mapTriangle.obj T
  have geZ : T.obj₃.IsGE 0 := by
    change ((DerivedCategory.Plus.singleFunctor _ (-1+1)).obj Z).IsGE 0
    rw [show (-1+1:ℤ)=0 by decide]
    infer_instance
  have geR : E.obj₃.IsGE 0 := F.isGE_rightDerivedFunctorPlus_obj T.obj₃ 0
  have iso := DerivedCategory.Plus.isIso_homologyMap_mor₁_of_isGE₃ E
    (F.rightDerivedFunctorPlus.map_distinguished T dist) (-1) 0 geR (by decide)
  exact ⟨(asIso ((H (-1:ℤ)).map E.mor₁)).symm ≪≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq F.rightDerivedFunctorPlus
      0 (-1) (-1) (by decide)).app M ≪≫ (Stacks.RightDerivedPlus.rightDerivedPlusZeroIso F).app M ≪≫
    F.mapIso eM⟩

/-- Only ordinary j_* on the bottom sheaf enters the constructibility
requirement. Arbitrary boundary monodromy and arbitrary two-term extensions
are allowed. -/
theorem planePerverseTruncation_of_denseDirectImage (K : (P).FullSubcategory)
    (ge : K.obj.IsGE (-1)) (le : K.obj.IsLE 0)
    (W : (V).Opens) (hne : (W : Set (V)).Nonempty)
    (Q R : ModuleCat.{1} Λ → Prop)
    (neg : Stacks.ConstantSheaf.IsLocallyConstantWith Λ W.toScheme.smallEtaleTopology Q
      ((etaleModuleInverseImage.{0,0} Λ W.ι).obj ((H (-1:ℤ)).obj K.obj)))
    (top : Stacks.ConstantSheaf.IsLocallyConstantWith Λ W.toScheme.smallEtaleTopology R
      ((etaleModuleInverseImage.{0,0} Λ W.ι).obj ((H 0).obj K.obj)))
    (hc : IsConstructibleEtaleModule Λ ((etaleModuleDirectImage.{0,0} Λ W.ι).obj
      ((etaleModuleInverseImage.{0,0} Λ W.ι).obj ((H (-1:ℤ)).obj K.obj)))) :
    (U).extensionProduct (U).rightOrthogonal K := by
  let I := etaleModuleInverseImage.{0,0} Λ W.ι
  let F := etaleModuleDirectImage.{0,0} Λ W.ι
  let N := (etaleModuleDerivedInverseImagePlus.{0,0} Λ W.ι).obj K.obj
  let e (n : ℤ) := (I.mapDerivedCategoryHomologyIso n).app (DerivedCategory.Plus.ι.obj K.obj)
  have geN : N.IsGE (-1) := (DerivedCategory.Plus.isGE_iff N (-1)).mpr (fun i hi ↦
    (I.map_isZero ((DerivedCategory.Plus.isGE_iff K.obj (-1)).mp ge i hi)).of_iso (e i))
  have leN : N.IsLE 0 := (DerivedCategory.Plus.isLE_iff N 0).mpr (fun i hi ↦
    (I.map_isZero ((DerivedCategory.Plus.isLE_iff K.obj 0).mp le i hi)).of_iso (e i))
  obtain ⟨bottom⟩ := denseDerivedBottom_iso k Λ W N geN leN
  apply planePerverseTruncation_of_denseDerivedBottom k Λ K ge le W hne Q R neg top
  exact (IsConstructibleEtaleModule Λ).prop_of_iso (bottom ≪≫ F.mapIso (e (-1))).symm hc

/-- On the affine plane the global perverse truncation axiom reduces to
ordinary j_* preserving constructibility for finite locally constant sheaves
on nonempty opens. No statement about the higher direct images is required. -/
theorem hasPlanePerverseTruncations_of_denseDirectImage
    (finiteDirect : ∀ (W : (V).Opens), (W : Set (V)).Nonempty →
      ∀ M : EtaleModules.{0,0} Λ W.toScheme,
        Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ W.toScheme.smallEtaleTopology M →
          IsConstructibleEtaleModule Λ ((etaleModuleDirectImage.{0,0} Λ W.ι).obj M)) :
    HasVectorPerverseTruncations k 2 Λ := by
  apply hasVectorPerverseTruncations_of_window
  intro K ge le
  obtain ⟨W,hW,hn,ht⟩ := exists_opens_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule Λ
    (K.property.2 (-1)) (K.property.2 0)
  apply planePerverseTruncation_of_denseDirectImage k Λ K ge le W hW _ _ hn ht
  exact finiteDirect W hW _ hn

end DimensionGrowth.Fourier
