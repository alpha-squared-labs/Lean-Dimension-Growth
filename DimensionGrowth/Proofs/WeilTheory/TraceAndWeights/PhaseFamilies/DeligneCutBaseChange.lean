/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierOpenDomainComparison
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Base change of the open and closed parts of a constructible selector.
The comparison is natural in the sheaf, including the transition maps of
an integral coefficient tower. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Deligne
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (f : Y ⟶ X) (O : X.Opens) (R : Type) [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "pull" => arithmeticPullback f (M)
local notation "V" => f ⁻¹ᵁ O
local notation "part" U:arg => etaleModuleOpenRestriction (Scheme.Opens.ι U) R ⋙ extensionByZero (Scheme.Opens.ι U) R
local notation "eps" U:arg => (extensionByZeroAdjunction (R := R) (Scheme.Opens.ι U)).counit

private theorem supportedPart (F : Sheaf X.smallEtaleTopology M) :
    IsIso ((eps V).app ((pull).obj ((part O).obj F))) := by
  apply Fourier.openCounit_isIso
  intro Ω _ _ p outside
  have off : (p ≫ f) default ∉ Set.range O.ι := by
    rw [Scheme.Opens.range_ι] at outside ⊢
    exact outside
  exact (extensionByZero_geometricBoundary O.ι _ (p ≫ f) off).of_iso
    ((arithmeticPullbackStalk f (M) p).app ((part O).obj F))

private theorem restrictPart (F : Sheaf X.smallEtaleTopology M) :
    IsIso ((part V).map ((pull).map ((eps O).app F))) := by
  let hom := (eps O).app F
  let t := (V).ι ≫ f
  have good : IsIso ((arithmeticPullback t (M)).map hom) := by
    apply (EtaleLinearHom.geometricStalks_conservative.isIso_iff _).mpr
    intro x
    apply (NatIso.isIso_map_iff (arithmeticPullbackStalk t (M) (geometricPoint x)) hom).mpr
    apply localization_interior_isIso
    rw [Scheme.Opens.range_ι]
    simp [t]
    exact x.property
  have h := (NatIso.isIso_map_iff (arithmeticPullbackComp (M) (V).ι f) hom).mp good
  have rc := (NatIso.isIso_map_iff (arithmeticPullbackOpenRestriction (M) (V).ι)
    ((pull).map hom)).mp h
  exact Functor.map_isIso (extensionByZero (V).ι R) _

/-- An isomorphism of open parts compatible with their maps into the
original sheaf. It is defined on every coefficient sheaf at once. -/
def openPartBaseChange : (part O) ⋙ (pull) ≅ (pull) ⋙ (part V) := by
  let H := (part O) ⋙ (pull)
  let a := Functor.whiskerLeft H (eps V)
  let b := Functor.whiskerRight (Functor.whiskerRight (eps O) (pull)) (part V)
  have : ∀ F, IsIso (a.app F) := fun F ↦ supportedPart f O R F
  have : ∀ F, IsIso (b.app F) := fun F ↦ restrictPart f O R F
  letI : IsIso a := NatIso.isIso_of_isIso_app _
  letI : IsIso b := NatIso.isIso_of_isIso_app _
  exact (asIso a).symm ≪≫ asIso b

@[reassoc] theorem openPartBaseChange_counit (F : Sheaf X.smallEtaleTopology M) :
    (openPartBaseChange f O R).hom.app F ≫ (eps V).app ((pull).obj F) = (pull).map ((eps O).app F) := by
  let h := (pull).map ((eps O).app F)
  have := supportedPart f O R F
  change _ ≫ _ = h
  apply (cancel_epi ((eps V).app ((pull).obj ((part O).obj F)))).mp
  rw [← Category.assoc]
  have square : (eps V).app ((pull).obj ((part O).obj F)) ≫ (openPartBaseChange f O R).hom.app F =
      (part V).map h := by
    dsimp only [openPartBaseChange,Iso.trans_hom,NatTrans.comp_app]
    simp [h]
  rw [square]
  exact (eps V).naturality h

private def boundaryComparisonApp (F : Sheaf X.smallEtaleTopology M) :
    (pull).obj ((constructibleBoundaryFunctor (R := R) O).obj F) ≅
      (constructibleBoundaryFunctor (R := R) V).obj ((pull).obj F) :=
  PreservesCokernel.iso (pull) ((eps O).app F) ≪≫
    cokernel.mapIso _ _ ((openPartBaseChange f O R).app F) (Iso.refl _)
      (by rw [Iso.refl_hom,Category.comp_id,Iso.app_hom]; exact (openPartBaseChange_counit f O R F).symm)

@[reassoc] private theorem boundaryComparisonApp_projection (F : Sheaf X.smallEtaleTopology M) :
    (pull).map (cokernel.π ((eps O).app F)) ≫ (boundaryComparisonApp f O R F).hom =
      cokernel.π ((eps V).app ((pull).obj F)) := by
  let h := (eps O).app F
  have eq : (pull).map (cokernel.π h) ≫ (PreservesCokernel.iso (pull) h).hom = cokernel.π ((pull).map h) := by
    apply (cancel_mono (PreservesCokernel.iso (pull) h).inv).mp
    rw [Category.assoc,Iso.hom_inv_id,Category.comp_id,PreservesCokernel.iso_inv,π_comp_cokernelComparison]
  dsimp only [boundaryComparisonApp,Iso.trans_hom]
  rw [← Category.assoc,eq]
  simp [h,cokernel.map]

/-- Pulling back the boundary quotient commutes with all the sheaf maps
in the coefficient tower. -/
def boundaryPartBaseChange : (constructibleBoundaryFunctor (R := R) O) ⋙ (pull) ≅
    (pull) ⋙ (constructibleBoundaryFunctor (R := R) V) := by
  refine NatIso.ofComponents (boundaryComparisonApp f O R) ?_
  intro F G u
  apply (cancel_epi ((pull).map (cokernel.π ((eps O).app F)))).mp
  change (pull).map _ ≫ (pull).map ((constructibleBoundaryFunctor O).map u) ≫ _ = _
  rw [← Category.assoc,← Functor.map_comp]
  dsimp only [constructibleBoundaryFunctor]
  rw [cokernel.π_desc,Functor.map_comp,Category.assoc,boundaryComparisonApp_projection,
    ← Category.assoc _ (boundaryComparisonApp f O R F).hom _,boundaryComparisonApp_projection]
  simp [constructibleBoundaryFunctor,cokernel.map]

local notation "Sh" T:arg => Sheaf (Scheme.smallEtaleTopology T) (M)

private def pairBaseChange {A B : Sh X ⥤ Sh X} {A' B' : Sh Y ⥤ Sh Y}
    (a : A ⋙ (pull) ≅ (pull) ⋙ A') (b : B ⋙ (pull) ≅ (pull) ⋙ B') :
    constructiblePairFunctor A B ⋙ (pull) ≅ (pull) ⋙ constructiblePairFunctor A' B' := by
  have : PreservesBinaryBiproducts (pull) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  refine NatIso.ofComponents (fun F ↦ (pull).mapBiprod _ _ ≪≫ biprod.mapIso (a.app F) (b.app F)) ?_
  intro F G h
  have ha := a.hom.naturality h
  have hb := b.hom.naturality h
  dsimp only [Functor.comp_map] at ha hb
  apply biprod.hom_ext
  · simp [constructiblePairFunctor,Category.assoc]
    rw [← Category.assoc,← Functor.map_comp,biprod.map_fst,Functor.map_comp,Category.assoc,ha]
  · simp [constructiblePairFunctor,Category.assoc]
    rw [← Category.assoc,← Functor.map_comp,biprod.map_snd,Functor.map_comp,Category.assoc,hb]

/-- A prescribed open/closed step on the arithmetic base pulls back to
that same step on the geometric fibre, naturally in all the coefficients. -/
def constructibleBranchBaseChange {A B : Sh X ⥤ Sh X} {A' B' : Sh Y ⥤ Sh Y}
    (a : A ⋙ (pull) ≅ (pull) ⋙ A') (b : B ⋙ (pull) ≅ (pull) ⋙ B') :
    constructibleOpenFunctor O A B ⋙ (pull) ≅ (pull) ⋙ constructibleOpenFunctor V A' B' :=
  pairBaseChange f R
    ((Functor.associator ..) ≪≫ Functor.isoWhiskerLeft A (openPartBaseChange f O R) ≪≫
      (Functor.associator ..).symm ≪≫ Functor.isoWhiskerRight a (part V) ≪≫ Functor.associator ..)
    ((Functor.associator ..) ≪≫ Functor.isoWhiskerLeft B (boundaryPartBaseChange f O R) ≪≫
      (Functor.associator ..).symm ≪≫ Functor.isoWhiskerRight b (constructibleBoundaryFunctor V) ≪≫ Functor.associator ..)

end DimensionGrowth.Deligne
