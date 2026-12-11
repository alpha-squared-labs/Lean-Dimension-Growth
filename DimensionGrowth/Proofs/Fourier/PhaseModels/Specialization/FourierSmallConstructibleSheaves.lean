/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierShriekGeneratorExtFinite
import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleLevelComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.ShriekConstantCopower
import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleEssentiallySmall
import Mathlib.CategoryTheory.EssentiallySmall

/-! A small category of constructible sheaves on a Noetherian scheme with
finite coefficients, using affine étale presentations from Stacks, Tag 095N. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology TopologicalSpace
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

private def shriekGeneratorMapIso (B : BigEtaleSite.{0}) (Z : B.Scheme) (A : Type) [CommRing A]
    {U V : SmallEtale B Z.obj Z.property} (e : U ≅ V) :
    smallEtaleShriekGenerator B Z A U ≅ smallEtaleShriekGenerator B Z A V := by
  letI := SmallEtale.hasSheafify_moduleCat.{0,0,0} B Z A
  let J := SmallEtale.topology B Z.obj Z.property
  let P := Sheaf.composeAndSheafify J (ModuleCat.copower (ModuleCat.of A (ULift.{1} A)))
  let L := (SmallEtale.sheafEquiv B Z.obj Z.property (ModuleCat.{1} A)).functor
  exact etaleModuleShriekConstantSheafEquivIso B Z A U ≪≫ L.mapIso
    (moduleShriekConstantIsoCopower B Z A U ≪≫ P.mapIso ((Sheaf.sheafifiedUliftYoneda.{0} J).mapIso e) ≪≫
      (moduleShriekConstantIsoCopower B Z A V).symm) ≪≫ (etaleModuleShriekConstantSheafEquivIso B Z A V).symm

/-- Finite presentations by affine étale shriek generators supply a type of
representatives for all constructible sheaves, and their Hom sets are finite. -/
theorem essentiallySmall_constructibleEtaleModules (A : Type) [CommRing A] [Finite A]
    (X : Scheme.{0}) [NoetherianSpace X] [QuasiSeparatedSpace X] :
    EssentiallySmall.{0} (IsConstructibleEtaleModule.{0,0} A (X := X)).FullSubcategory := by
  classical
  let B := BigEtaleSite.containing X
  let Z := B.obj X (BigEtaleSite.contains_containing X)
  let P := IsConstructibleEtaleModule.{0,0} A (X := X)
  let K := IsBigSiteConstructibleEtaleModule B Z A
  let Aff : ObjectProperty (SmallEtale B Z.obj Z.property) := fun V ↦ IsAffine V.obj.left.obj
  have : EssentiallySmall.{0} Aff.FullSubcategory := essentiallySmall_of_fully_faithful Aff.ι
  let e := equivSmallModel.{0} Aff.FullSubcategory
  let I := Σ n : ℕ, Fin n → SmallModel.{0} Aff.FullSubcategory
  let gen (i : I) := ∐ fun t : Fin i.1 ↦ smallEtaleShriekGenerator B Z A (e.inverse.obj (i.2 t)).obj
  have : CompactSpace Z.obj := inferInstanceAs (CompactSpace X)
  have : QuasiSeparatedSpace Z.obj := inferInstanceAs (QuasiSeparatedSpace X)
  have := isWeakSerreClass_isBigSiteConstructibleEtaleModule B Z A
  have : K.IsClosedUnderFiniteCoproducts := isClosedUnderFiniteCoproducts_isConstructibleEtaleModule B Z A
  have cg (i : I) : K (gen i) := by
    apply K.prop_coproduct
    intro t
    have : IsAffine (e.inverse.obj (i.2 t)).obj.obj.left.obj := (e.inverse.obj (i.2 t)).property
    exact isConstructibleEtaleModule_etaleModuleShriekConstant B Z A _
  have eqP (F : EtaleModules.{0,0} A X) : P F ↔ K F := isConstructibleEtaleModule_iff_isConstructibleModuleSheaf A B Z.property F
  have cov (F : EtaleModules.{0,0} A X) (cf : K F) : ∃ (i : I) (f : gen i ⟶ F), Epi f := by
    obtain ⟨n,U,aff,p,epi⟩ := exists_epi_sigma_smallEtaleShriekGenerator B Z A F cf
    let V (t : Fin n) : Aff.FullSubcategory := ⟨U t,aff t⟩
    let i : I := ⟨n,fun t ↦ e.functor.obj (V t)⟩
    let s : gen i ≅ ∐ fun t ↦ smallEtaleShriekGenerator B Z A (U t) :=
      Sigma.mapIso (fun t ↦ shriekGeneratorMapIso B Z A (Aff.ι.mapIso (e.unitIso.app (V t)).symm))
    exact ⟨i,s.hom ≫ p,inferInstance⟩
  have (i j : I) : Finite (gen i ⟶ gen j) := finiteHom_constructibleModules A _ _ ((eqP _).mpr (cg i)) ((eqP _).mpr (cg j))
  let D := Σ i : I, Σ j : I, (gen i ⟶ gen j)
  have : Small.{0} D := by dsimp only [D]; infer_instance
  let code (s : D) := toSkeleton (cokernel s.2.2)
  refine (essentiallySmall_iff _).mpr ⟨small_of_injective_of_exists code P.ι.mapSkeleton_injective ?_,?_⟩
  · intro y
    let F := (fromSkeleton _).obj y
    obtain ⟨j,p,epi⟩ := cov F.obj ((eqP _).mp F.property)
    obtain ⟨i,q,hq⟩ := cov (kernel p) (K.prop_kernel p (cg j) ((eqP _).mp F.property))
    let f := q ≫ kernel.ι p
    let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
    have ex : S.ShortExact := ⟨ShortComplex.exact_kernel _⟩
    let c : cokernel f ≅ F.obj := cokernelEpiComp (kernel.ι p) q ≪≫
      IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) ex.exact.gIsCokernel
    exact ⟨⟨i,j,f⟩,congr_toSkeleton_of_iso c⟩
  · constructor
    intro F G
    have : Finite (P.ι.obj F ⟶ P.ι.obj G) := finiteHom_constructibleModules A _ _ F.property G.property
    exact small_of_injective (P.ι.map_injective (X := F) (Y := G))

end DimensionGrowth.Fourier
