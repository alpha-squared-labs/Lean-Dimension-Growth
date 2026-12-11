/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseStratumFiniteDirect
public import DimensionGrowth.Proofs.Fourier.Perverse.CurvesAndSurfaces.FourierPerversePlaneAmbientComparison
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle
import StacksFrontier.AlgebraicGeometry.HigherDirectImage.RightDerivedPlus
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Leray
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.InverseImageNoPunctualSections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel

/-! The derived adjunction at a normal quasi-finite stratum, including strata in the boundary. -/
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
variable (k : Type) [Field k] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "A₀" => EtaleModules.{0,0} Λ (V)
local notation "P" => vectorBoundedConstructible k m Λ
local notation "U" => vectorUpperCondition k m Λ 0
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (A₀) i
local notation "G" s:arg => etaleModuleForgetAb.{0,0} Λ (V) ⋙ smallEtaleStalkAb (GeometricPoint.hom s)


variable {W : Scheme.{0}} [IsIntegral W] [IsNormal W] [IsNoetherian W]

omit [IsNormal W] in
/-- A perverse support bound restricts to generic vanishing on any integral
stratum whose generic image has transcendence degree at least n. -/
theorem vectorUpper_stratum_punctual (j : W ⟶ (V)) (n : ℕ)
    (dim : n ≤ residueTrdeg k (fourierVectorBase k m) (j (genericPoint W)))
    (K : (P).FullSubcategory) (up : (U) K) (i : ℤ) (hi : 0 < i+n) :
    IsPunctualEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor _ i).obj
      ((etaleModuleDerivedInverseImagePlus.{0,0} Λ j).obj K.obj)) := by
  let M := (H i).obj K.obj
  obtain ⟨e⟩ := nonempty_homology_etaleModuleDerivedInverseImagePlus_iso Λ j K.obj i
  apply IsPunctualEtaleModule.of_mono e.hom
  apply (punctual_iff_genericStalks Λ _ (isConstructibleEtaleModule_etaleModuleInverseImage
    Λ j M (K.property.2 i))).mpr
  intro s hs
  apply (isZero_perverseStalk_pullback_iff Λ j s M).mpr
  apply up i (s.map j) n _ hi
  change _ ≤ residueTrdeg k _ (j (s.hom default))
  rwa [hs]

/-- In residue dimension at least two, a lisse two-degree complex on a
normal stratum has derived direct image in the ambient right orthogonal. -/
theorem vectorUpper_to_stratumDerivedDirectImage_zero (j : W ⟶ (V))
    (dim : 2 ≤ residueTrdeg k (fourierVectorBase k m) (j (genericPoint W)))
    (N : DerivedCategory.Plus (EtaleModules.{0,0} Λ W))
    (geN : N.IsGE (-1)) (leN : N.IsLE 0) (Q R : ModuleCat.{1} Λ → Prop)
    (neg : Stacks.ConstantSheaf.IsLocallyConstantWith Λ W.smallEtaleTopology Q
      ((DerivedCategory.Plus.homologyFunctor _ (-1)).obj N))
    (top : Stacks.ConstantSheaf.IsLocallyConstantWith Λ W.smallEtaleTopology R
      ((DerivedCategory.Plus.homologyFunctor _ 0).obj N))
    (K : (P).FullSubcategory) (up : (U) K)
    (f : K.obj ⟶ (etaleModuleDirectImage.{0,0} Λ j).rightDerivedFunctorPlus.obj N) : f=0 := by
  let I := etaleModuleInverseImage.{0,0} Λ j
  let adj := (etaleModuleInverseImageAdj.{0,0} Λ j).rightDerivedFunctorPlus.ofNatIsoLeft
    I.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus
  apply (adj.homEquiv K.obj N).symm.injective
  have le : ((etaleModuleDerivedInverseImagePlus.{0,0} Λ j).obj K.obj).IsLE 0 := by
    apply (DerivedCategory.Plus.isLE_iff _ _).mpr
    intro i hi
    obtain ⟨e⟩ := nonempty_homology_etaleModuleDerivedInverseImagePlus_iso Λ j K.obj i
    exact (I.map_isZero (((DerivedCategory.Plus.isLE_iff K.obj 0).mp
      (vectorUpperCondition_isLE k m Λ K 0 up)) i hi)).of_iso e
  have z := punctualWindow_to_lisseWindow_zero Λ _ N le
    (vectorUpper_stratum_punctual k m Λ j 2 (by simpa using dim) K up (-1) (by decide))
    (vectorUpper_stratum_punctual k m Λ j 2 (by simpa using dim) K up 0 (by decide)) geN leN Q R neg top
  exact (z _).trans (z _).symm
omit [Finite Λ] [AlgebraicGeometry.IsIntegral W] [IsNormal W] [AlgebraicGeometry.IsNoetherian W] in
/-- For a two-degree complex on a stratum, the bottom cohomology
of the derived direct image is the ordinary direct image of the bottom sheaf. -/
theorem stratumDerivedBottom_iso (j : W ⟶ (V)) (N : DerivedCategory.Plus (EtaleModules.{0,0} Λ W))
    (ge : N.IsGE (-1)) (le : N.IsLE 0) :
    Nonempty (((H (-1:ℤ)).obj ((etaleModuleDirectImage.{0,0} Λ j).rightDerivedFunctorPlus.obj N)) ≅
      (etaleModuleDirectImage.{0,0} Λ j).obj ((DerivedCategory.Plus.homologyFunctor _ (-1)).obj N)) := by
  let F := etaleModuleDirectImage.{0,0} Λ j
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


/-- At every normal stratum of residue dimension ≥2 on which its two
cohomology sheaves are lisse, a complex has a genuine derived comparison
whose bottom is constructible and injective on the whole stratum. -/
theorem vectorWindow_stratumComparison (K : (P).FullSubcategory)
    (ge : K.obj.IsGE (-1)) (le : K.obj.IsLE 0)
    (j : W ⟶ (V)) [IsSeparated j] [LocallyQuasiFinite j] [LocallyOfFiniteType j] [QuasiCompact j]
    (dim : 2 ≤ residueTrdeg k (fourierVectorBase k m) (j (genericPoint W)))
    (neg : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ W.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} Λ j).obj ((H (-1:ℤ)).obj K.obj)))
    (top : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ W.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} Λ j).obj ((H 0).obj K.obj))) :
    ∃ (Y : DerivedCategory.Plus (A₀)) (u : K.obj ⟶ Y),
      Y.IsGE (-1) ∧ IsConstructibleEtaleModule Λ ((H (-1:ℤ)).obj Y) ∧
      (∀ X : (P).FullSubcategory, (U) X → ∀ h : X.obj ⟶ Y, h=0) ∧
      Mono ((etaleModuleInverseImage.{0,0} Λ j).map ((H (-1:ℤ)).map u)) := by
  let I := etaleModuleInverseImage.{0,0} Λ j
  let Rj := (etaleModuleDirectImage.{0,0} Λ j).rightDerivedFunctorPlus
  let N := (etaleModuleDerivedInverseImagePlus.{0,0} Λ j).obj K.obj
  let adj := (etaleModuleInverseImageAdj.{0,0} Λ j).rightDerivedFunctorPlus.ofNatIsoLeft
    I.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus
  let u := adj.unit.app K.obj
  let e (n : ℤ) := (I.mapDerivedCategoryHomologyIso n).app (DerivedCategory.Plus.ι.obj K.obj)
  have geN : N.IsGE (-1) := (DerivedCategory.Plus.isGE_iff N (-1)).mpr (fun i hi ↦
    (I.map_isZero ((DerivedCategory.Plus.isGE_iff K.obj (-1)).mp ge i hi)).of_iso (e i))
  have leN : N.IsLE 0 := (DerivedCategory.Plus.isLE_iff N 0).mpr (fun i hi ↦
    (I.map_isZero ((DerivedCategory.Plus.isLE_iff K.obj 0).mp le i hi)).of_iso (e i))
  have c := isLocallyConstantWith_of_iso.{0} Λ _ (e (-1)).symm neg
  have d := isLocallyConstantWith_of_iso.{0} Λ _ (e 0).symm top
  obtain ⟨bottom⟩ := stratumDerivedBottom_iso k m Λ j N geN leN
  have hc := vectorStratum_lisseDirectImage_constructible k m Λ j _ neg
  refine ⟨Rj.obj N,u,(etaleModuleDirectImage.{0,0} Λ j).isGE_rightDerivedFunctorPlus_obj N (-1),
    (IsConstructibleEtaleModule Λ).prop_of_iso
      (bottom ≪≫ (etaleModuleDirectImage.{0,0} Λ j).mapIso (e (-1))).symm hc,
    fun X hx ↦ vectorUpper_to_stratumDerivedDirectImage_zero k m Λ j dim N geN leN _ _ c d X hx,?_⟩
  let a := (H (-1:ℤ)).map u
  have dm : IsSplitMono ((etaleModuleDerivedInverseImagePlus.{0,0} Λ j).map u) :=
    IsSplitMono.mk' ⟨adj.counit.app N,adj.left_triangle_components K.obj⟩
  let J := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ W) (-1)
  have : Mono (I.map a) := by
    let θ := I.mapDerivedCategoryHomologyIso (-1)
    let B := Rj.obj N
    let eB := θ.app (DerivedCategory.Plus.ι.obj B)
    let eA := θ.app (DerivedCategory.Plus.ι.obj K.obj)
    have eq : J.map ((etaleModuleDerivedInverseImagePlus.{0,0} Λ j).map u) ≫ eB.hom = eA.hom ≫ I.map a := θ.hom.naturality (DerivedCategory.Plus.ι.map u)
    have : Mono (eA.hom ≫ I.map a) := by
      rw [←eq]
      exact inferInstanceAs (Mono (J.map ((etaleModuleDerivedInverseImagePlus.{0,0} Λ j).map u) ≫ _))
    have fac : eA.inv ≫ (eA.hom ≫ I.map a) = I.map a := eA.inv_hom_id_assoc _
    exact fac ▸ (inferInstanceAs (Mono (eA.inv ≫ (eA.hom ≫ I.map a))))
  infer_instance

end DimensionGrowth.Fourier
