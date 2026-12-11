/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneChartSelectorBaseChange
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFiniteDirectImageModules
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteDirectImageExact

/-! Finite direct image of the actual coefficient selector on the pullback
of an open/closed presentation. The comparison is natural before taking
compact cohomology or the coefficient limit. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Deligne
open EtaleCompactSections EtaleBaseChange
open scoped ZeroObject
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Y X : Scheme.{0}} (f : Y ⟶ X) [IsFinite f] (O : X.Opens) (R : Type) [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "pf" => push f R
local notation "V" => f ⁻¹ᵁ O
local notation "part" U:arg => etaleModuleOpenRestriction (Scheme.Opens.ι U) R ⋙ extensionByZero (Scheme.Opens.ι U) R
local notation "eps" U:arg => (extensionByZeroAdjunction (R := R) (Scheme.Opens.ι U)).counit

private theorem supportedPart (F : Sheaf Y.smallEtaleTopology M) :
    IsIso ((eps O).app ((pf).obj ((part V).obj F))) :=
  extensionByZeroCounit_isIso_of_boundary O.ι _ (properDirectImage_extensionByZero_boundary
    (isPullback_morphismRestrict f O) ((etaleModuleOpenRestriction (V).ι R).obj F))

omit [IsFinite f] in
private theorem restrictPart (F : Sheaf Y.smallEtaleTopology M) :
    IsIso ((part O).map ((pf).map ((eps V).app F))) := by
  let ρ := etaleModuleOpenRestriction (V).ι R
  let a := extensionByZeroAdjunction (R := R) (V).ι
  have : IsIso (a.unit.app (ρ.obj F)) := localizationUnitIso _ _
  have h : IsIso (ρ.map (a.counit.app F)) := by
    rw [← IsIso.inv_eq_of_hom_inv_id (a.right_triangle_components F)]
    infer_instance
  have : IsIso (((ρ ⋙ push (f ∣_ O) R)).map (a.counit.app F)) :=
    Functor.map_isIso (push (f ∣_ O) R) (ρ.map (a.counit.app F))
  have : IsIso ((etaleModuleOpenRestriction O.ι R).map ((pf).map ((eps V).app F))) :=
    (NatIso.isIso_map_iff (directImageOpenRestriction (R := R) (isPullback_morphismRestrict f O)) _).mpr this
  exact Functor.map_isIso (extensionByZero O.ι R) _

/-- An isomorphism of open parts compatible with their maps into the
original sheaf. It is defined on every coefficient sheaf at once. -/
def finiteImageOpenPart : (part V) ⋙ (pf) ≅ (pf) ⋙ (part O) := by
  let H := (part V) ⋙ (pf)
  let a := Functor.whiskerLeft H (eps O)
  let b := Functor.whiskerRight (Functor.whiskerRight (eps V) (pf)) (part O)
  have : ∀ F, IsIso (a.app F) := fun F ↦ supportedPart f O R F
  have : ∀ F, IsIso (b.app F) := fun F ↦ restrictPart f O R F
  letI : IsIso a := NatIso.isIso_of_isIso_app _
  letI : IsIso b := NatIso.isIso_of_isIso_app _
  exact (asIso a).symm ≪≫ asIso b

@[reassoc] theorem finiteImageOpenPart_counit (F : Sheaf Y.smallEtaleTopology M) :
    (finiteImageOpenPart f O R).hom.app F ≫ (eps O).app ((pf).obj F) = (pf).map ((eps V).app F) := by
  let h := (pf).map ((eps V).app F)
  have := supportedPart f O R F
  change _ ≫ _ = h
  apply (cancel_epi ((eps O).app ((pf).obj ((part V).obj F)))).mp
  rw [← Category.assoc]
  have square : (eps O).app ((pf).obj ((part V).obj F)) ≫ (finiteImageOpenPart f O R).hom.app F =
      (part O).map h := by
    dsimp only [finiteImageOpenPart,Iso.trans_hom,NatTrans.comp_app]
    simp [h]
  rw [square]
  exact (eps O).naturality h

private def boundaryComparisonApp (F : Sheaf Y.smallEtaleTopology M) :
    (pf).obj ((constructibleBoundaryFunctor (R := R) V).obj F) ≅
      (constructibleBoundaryFunctor (R := R) O).obj ((pf).obj F) :=
  letI : (pf).PreservesHomology := finite_push_exact f R
  letI : PreservesFiniteColimits (pf) := Functor.preservesFiniteColimits_of_preservesHomology _
  PreservesCokernel.iso (pf) ((eps V).app F) ≪≫
    cokernel.mapIso _ _ ((finiteImageOpenPart f O R).app F) (Iso.refl _)
      (by rw [Iso.refl_hom,Category.comp_id,Iso.app_hom]; exact (finiteImageOpenPart_counit f O R F).symm)

@[reassoc] private theorem boundaryComparisonApp_projection (F : Sheaf Y.smallEtaleTopology M) :
    (pf).map (cokernel.π ((eps V).app F)) ≫ (boundaryComparisonApp f O R F).hom =
      cokernel.π ((eps O).app ((pf).obj F)) := by
  let : (pf).PreservesHomology := finite_push_exact f R
  let : PreservesFiniteColimits (pf) := Functor.preservesFiniteColimits_of_preservesHomology _
  let h := (eps V).app F
  have eq : (pf).map (cokernel.π h) ≫ (PreservesCokernel.iso (pf) h).hom = cokernel.π ((pf).map h) := by
    apply (cancel_mono (PreservesCokernel.iso (pf) h).inv).mp
    rw [Category.assoc,Iso.hom_inv_id,Category.comp_id,PreservesCokernel.iso_inv,π_comp_cokernelComparison]
  dsimp only [boundaryComparisonApp,Iso.trans_hom]
  rw [← Category.assoc,eq]
  simp [h,cokernel.map]

/-- Taking finite direct image of the boundary quotient commutes with all the sheaf maps
in the coefficient tower. -/
def finiteImageBoundaryPart : (constructibleBoundaryFunctor (R := R) V) ⋙ (pf) ≅
    (pf) ⋙ (constructibleBoundaryFunctor (R := R) O) := by
  letI : (pf).PreservesHomology := finite_push_exact f R
  letI : PreservesFiniteColimits (pf) := Functor.preservesFiniteColimits_of_preservesHomology _
  refine NatIso.ofComponents (boundaryComparisonApp f O R) ?_
  intro F G u
  apply (cancel_epi ((pf).map (cokernel.π ((eps V).app F)))).mp
  change (pf).map _ ≫ (pf).map ((constructibleBoundaryFunctor V).map u) ≫ _ = _
  rw [← Category.assoc,← Functor.map_comp]
  dsimp only [constructibleBoundaryFunctor]
  rw [cokernel.π_desc,Functor.map_comp,Category.assoc,boundaryComparisonApp_projection,
    ← Category.assoc _ (boundaryComparisonApp f O R F).hom _,boundaryComparisonApp_projection]
  simp [constructibleBoundaryFunctor,cokernel.map]

local notation "Sh" T:arg => Sheaf (Scheme.smallEtaleTopology T) (M)

private def finiteImagePair {A B : Sh Y ⥤ Sh Y} {A' B' : Sh X ⥤ Sh X}
    (a : A ⋙ (pf) ≅ (pf) ⋙ A') (b : B ⋙ (pf) ≅ (pf) ⋙ B') :
    constructiblePairFunctor A B ⋙ (pf) ≅ (pf) ⋙ constructiblePairFunctor A' B' := by
  have : PreservesBinaryBiproducts (pf) := preservesBinaryBiproducts_of_preservesBinaryProducts _
  refine NatIso.ofComponents (fun F ↦ (pf).mapBiprod _ _ ≪≫ biprod.mapIso (a.app F) (b.app F)) ?_
  intro F G h
  have ha := a.hom.naturality h
  have hb := b.hom.naturality h
  dsimp only [Functor.comp_map] at ha hb
  apply biprod.hom_ext
  · simp [constructiblePairFunctor,Category.assoc]
    rw [← Category.assoc,← Functor.map_comp,biprod.map_fst,Functor.map_comp,Category.assoc,ha]
  · simp [constructiblePairFunctor,Category.assoc]
    rw [← Category.assoc,← Functor.map_comp,biprod.map_snd,Functor.map_comp,Category.assoc,hb]

/-- Finite direct image carries a pulled-back open/closed step to
the prescribed step on the base, naturally in all the coefficients. -/
def finiteImageBranch {A B : Sh Y ⥤ Sh Y} {A' B' : Sh X ⥤ Sh X}
    (a : A ⋙ (pf) ≅ (pf) ⋙ A') (b : B ⋙ (pf) ≅ (pf) ⋙ B') :
    constructibleOpenFunctor V A B ⋙ (pf) ≅ (pf) ⋙ constructibleOpenFunctor O A' B' :=
  finiteImagePair f R
    ((Functor.associator ..) ≪≫ Functor.isoWhiskerLeft A (finiteImageOpenPart f O R) ≪≫
      (Functor.associator ..).symm ≪≫ Functor.isoWhiskerRight a (part O) ≪≫ Functor.associator ..)
    ((Functor.associator ..) ≪≫ Functor.isoWhiskerLeft B (finiteImageBoundaryPart f O R) ≪≫
      (Functor.associator ..).symm ≪≫ Functor.isoWhiskerRight b (constructibleBoundaryFunctor O) ≪≫ Functor.associator ..)

/-- Finite direct image through a constructible mask, on the entire coefficient category. -/
def OpenClosedCut.selectorFiniteImage (T : OpenClosedCut X) :
    (T.pull f).selector R ⋙ (pf) ≅ (pf) ⋙ T.selector R := by
  let MY := Sheaf Y.smallEtaleTopology M
  let MX := Sheaf X.smallEtaleTopology M
  induction T with
  | retain => exact (Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm)
  | discard =>
    have left (F : Sheaf Y.smallEtaleTopology M) := (pf).map_isZero
      (((evaluation MY MY).obj F).map_isZero (isZero_zero _))
    have right (F : Sheaf Y.smallEtaleTopology M) := ((evaluation MX MX).obj ((pf).obj F)).map_isZero (isZero_zero _)
    exact NatIso.ofComponents (fun F ↦ (left F).iso (right F)) fun {F G} _ ↦ (left F).eq_of_src _ _
  | branch O l r hl hr => exact finiteImageBranch f O R hl hr

end DimensionGrowth.Deligne
