/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.CurvesAndSurfaces.FourierPerversePlaneComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule
public import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.Algebra.Homology.DerivedCategory.HomEqualDegree

/-! Orthogonality for the true derived direct image of local systems
on a dense open, allowing arbitrary monodromy along its boundary. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard hasSheafify_over_etaleModules_locallyConstantSections
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ]

section
variable {X : Scheme.{0}} [IsIntegral X] [IsNormal X]
local notation "A₀" => EtaleModules.{0,0} Λ X
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (A₀) i
local notation "S" i:arg => DerivedCategory.Plus.singleFunctor (A₀) i

private theorem punctualWindow_to_lisseMinusOne_zero (K : DerivedCategory.Plus (A₀))
    (le : K.IsLE 0) (pNeg : IsPunctualEtaleModule Λ ((H (-1:ℤ)).obj K))
    (p₀ : IsPunctualEtaleModule Λ ((H 0).obj K)) (M : A₀)
    (Q : ModuleCat.{1} Λ → Prop) (loc : Stacks.ConstantSheaf.IsLocallyConstantWith Λ X.smallEtaleTopology Q M)
    (f : K ⟶ (S (-1:ℤ)).obj M) : f=0 := by
  let t :=DerivedCategory.Plus.TStructure.t (C := (A₀))
  let L := (t.truncLT 0).obj K
  let R := (t.truncGE 0).obj K
  let D := (t.triangleLTGE 0).obj K
  have dist := t.triangleLTGE_distinguished 0 K
  have l : L.IsLE (-1) := t.isLE_truncLT_obj K 0 (-1) (by decide)
  have hι := DerivedCategory.Plus.isIso_homologyMap_truncLTι_app 0 (-1) (by decide) K
  have pL : IsPunctualEtaleModule Λ ((H (-1:ℤ)).obj L) :=
    pNeg.of_mono ((H (-1:ℤ)).map ((t.truncLTι 0).app K))
  have zL : D.mor₁ ≫ f = 0 := by
    have : D.obj₁.IsLE (-1) := l
    apply DerivedCategory.Plus.ι.map_injective
    rw [Functor.map_zero]
    apply DerivedCategory.eq_zero_of_isLE_of_isGE_of_homologyFunctor_map_eq_zero (-1)
    change (H (-1:ℤ)).map (D.mor₁ ≫ f)=0
    let e := (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := (A₀)) (-1)).app M
    apply (cancel_mono e.hom).mp
    rw [zero_comp]
    exact pL.eq_zero_of_isLocallyConstantWith Q loc _
  obtain ⟨g,hg⟩ := Triangle.yoneda_exact₂ D dist f zL
  have geR : R.IsGE 0 := inferInstanceAs (t.IsGE ((t.truncGE 0).obj K) 0)
  have leR : R.IsLE 0 := inferInstanceAs (t.IsLE ((t.truncGE 0).obj K) 0)
  obtain ⟨N,⟨e⟩⟩ := DerivedCategory.Plus.exists_iso_singleFunctor_obj_of_isGE_of_isLE R 0
  have hπ := DerivedCategory.Plus.isIso_homologyMap_truncGEπ_app 0 0 (by decide) K
  let cmp := asIso ((H 0).map ((t.truncGEπ 0).app K)) ≪≫ (H 0).mapIso e ≪≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := (A₀)) 0).app N
  have pN : IsPunctualEtaleModule Λ N := p₀.of_epi cmp.hom
  have zR : g = 0 := by
    apply (cancel_epi e.inv).mp
    rw [comp_zero]
    exact singleFunctor_hom_eq_zero_of_isPunctual_of_isLocallyConstantWith Λ pN Q loc 0 (-1) (by decide) _
  rw [hg,zR,comp_zero]


/-- All maps from a complex with generically vanishing top two ordinary
cohomology sheaves to a two-degree locally constant complex vanish on
a normal integral scheme. -/
theorem punctualWindow_to_lisseWindow_zero (K N : DerivedCategory.Plus (A₀))
    (le : K.IsLE 0) (pNeg : IsPunctualEtaleModule Λ ((H (-1:ℤ)).obj K))
    (p₀ : IsPunctualEtaleModule Λ ((H 0).obj K)) (geN : N.IsGE (-1)) (leN : N.IsLE 0)
    (Q R : ModuleCat.{1} Λ → Prop)
    (neg : Stacks.ConstantSheaf.IsLocallyConstantWith Λ X.smallEtaleTopology Q ((H (-1:ℤ)).obj N))
    (top : Stacks.ConstantSheaf.IsLocallyConstantWith Λ X.smallEtaleTopology R ((H 0).obj N))
    (f : K ⟶ N) : f=0 := by
  have : N.IsLE (-1+1) := by simpa using leN
  obtain ⟨M,Z,i,p,b,dist,⟨eM⟩,⟨eZ⟩⟩ :=
    Stacks.DerivedCategoryPlus.exists_distTriang_singleFunctor_of_isGE_of_isLE N (-1)
  let D := Triangle.mk i p b
  have : (DerivedCategory.Plus.ι.obj ((S (-1+1:ℤ)).obj Z)).IsGE 0 := by
    rw [show (-1+1:ℤ)=0 by decide, DerivedCategory.Plus.isGE_ι_obj_iff]
    infer_instance
  have zp : f ≫ p = 0 := by
    apply DerivedCategory.Plus.ι.map_injective
    rw [Functor.map_zero]
    apply DerivedCategory.eq_zero_of_isLE_of_isGE_of_homologyFunctor_map_eq_zero 0
    change (H 0).map (f ≫ p) = 0
    let e := (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := (A₀)) 0).app Z ≪≫ eZ
    apply (cancel_mono e.hom).mp
    rw [zero_comp]
    exact p₀.eq_zero_of_isLocallyConstantWith R top _
  obtain ⟨l,hl⟩ := Triangle.coyoneda_exact₂ D dist f zp
  have zl : l=0 := by
    apply (cancel_mono ((S (-1:ℤ)).mapIso eM).hom).mp
    rw [zero_comp]
    exact punctualWindow_to_lisseMinusOne_zero Λ K le pNeg p₀ _ Q neg _
  rw [hl,zl,zero_comp]
end

variable (k : Type) [Field k] (m : ℕ) [Finite Λ]
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "P" => vectorBoundedConstructible k m Λ
local notation "U" => vectorUpperCondition k m Λ 0

/-- On every nonempty open of affine space the top two cohomology sheaves
of the inverse image of an upper object vanish on a dense open when m≥2. -/
theorem vectorUpper_denseOpen_punctual (W : (V).Opens) (hne : (W : Set (V)).Nonempty)
    (K : (P).FullSubcategory) (up : (U) K) (i : ℤ) (hi : 0 < i+m) :
    IsPunctualEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor _ i).obj
      ((etaleModuleDerivedInverseImagePlus.{0,0} Λ W.ι).obj K.obj)) := by
  have : Nonempty W.toScheme := hne.to_subtype
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  let M := (DerivedCategory.Plus.homologyFunctor _ i).obj K.obj
  have cM := K.property.2 i
  have pt := vectorUpperCondition_punctual k m Λ K up i hi
  obtain ⟨e⟩ := nonempty_homology_etaleModuleDerivedInverseImagePlus_iso Λ W.ι K.obj i
  apply IsPunctualEtaleModule.of_mono e.hom
  apply (punctual_iff_genericStalks Λ _ (isConstructibleEtaleModule_etaleModuleInverseImage Λ W.ι M cM)).mpr
  intro s hs
  apply (isZero_perverseStalk_pullback_iff Λ W.ι s M).mpr
  apply (punctual_iff_genericStalks Λ M cM).mp pt (s.map W.ι)
  change W.ι (s.hom default) = _
  rw [hs,genericPoint_eq_of_isOpenImmersion W.ι]

/-- The actual Rj_* of a complex with locally constant cohomology in
degrees −1 and 0 admits no maps from the affine upper-perverse half, for
any nonempty open j. The local systems are only defined on that open. -/
theorem vectorUpper_to_denseDerivedDirectImage_zero (hm : 2 ≤ m) (W : (V).Opens)
    (hne : (W : Set (V)).Nonempty) (N : DerivedCategory.Plus (EtaleModules.{0,0} Λ W.toScheme))
    (geN : N.IsGE (-1)) (leN : N.IsLE 0) (Q R : ModuleCat.{1} Λ → Prop)
    (neg : Stacks.ConstantSheaf.IsLocallyConstantWith Λ W.toScheme.smallEtaleTopology Q
      ((DerivedCategory.Plus.homologyFunctor _ (-1)).obj N))
    (top : Stacks.ConstantSheaf.IsLocallyConstantWith Λ W.toScheme.smallEtaleTopology R
      ((DerivedCategory.Plus.homologyFunctor _ 0).obj N))
    (K : (P).FullSubcategory) (up : (U) K)
    (f : K.obj ⟶ (etaleModuleDirectImage.{0,0} Λ W.ι).rightDerivedFunctorPlus.obj N) : f=0 := by
  have : Nonempty W.toScheme := hne.to_subtype
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  have : IsNormal (V) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal W.toScheme := isNormal_of_smooth W.ι
  let I := etaleModuleInverseImage.{0,0} Λ W.ι
  let adj := (etaleModuleInverseImageAdj.{0,0} Λ W.ι).rightDerivedFunctorPlus.ofNatIsoLeft
    I.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus
  apply (adj.homEquiv K.obj N).symm.injective
  have le : ((etaleModuleDerivedInverseImagePlus.{0,0} Λ W.ι).obj K.obj).IsLE 0 := by
    apply (DerivedCategory.Plus.isLE_iff _ _).mpr
    intro i hi
    obtain ⟨e⟩ := nonempty_homology_etaleModuleDerivedInverseImagePlus_iso Λ W.ι K.obj i
    exact (I.map_isZero (((DerivedCategory.Plus.isLE_iff K.obj 0).mp
      (vectorUpperCondition_isLE k m Λ K 0 up)) i hi)).of_iso e
  have z := punctualWindow_to_lisseWindow_zero Λ _ N le
    (vectorUpper_denseOpen_punctual Λ k m W hne K up (-1) (by omega))
    (vectorUpper_denseOpen_punctual Λ k m W hne K up 0 (by omega)) geN leN Q R neg top
  exact (z _).trans (z _).symm

end DimensionGrowth.Fourier
