/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneCutStalks
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderDiagramPullback
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneCutBaseChange
import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientExtensionStalk
import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactBaseChange

/-! Change of coefficient rings for the entire canonical constructible selector. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped ZeroObject
namespace DimensionGrowth.Fourier
open Deligne EtaleCompactSections EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} (O : X.Opens) {R L : Type} [CommRing R] [CommRing L] (h : R →+* L)
local notation "M" A:arg => ModuleCat.{0} A
local notation "Sh" A:arg => Sheaf X.smallEtaleTopology (M A)
local notation "E" => extendCoeff X h
local notation "part" A:arg => etaleModuleOpenRestriction O.ι A ⋙ extensionByZero O.ι A
local notation "eps" A:arg => (extensionByZeroAdjunction (R := A) O.ι).counit

local instance : (extendCoeff X h).IsLeftAdjoint := (coeffAdj X h).isLeftAdjoint

private theorem supportedPart (F : Sh R) : IsIso ((eps L).app ((E).obj ((part R).obj F))) := by
  apply openCounit_isIso
  intro Ω _ _ p outside
  let Φ := Scheme.pointSmallEtale p
  let z := extensionByZero_geometricBoundary O.ι ((etaleModuleOpenRestriction O.ι R).obj F) p outside
  exact ((ModuleCat.extendScalars h).map_isZero z).of_iso (extendScalarsStalk h ((part R).obj F) Φ)

private theorem restrictPart (F : Sh R) : IsIso ((part L).map ((E).map ((eps R).app F))) := by
  let f := (eps R).app F
  let u := Functor.isoWhiskerLeft (E) (arithmeticPullbackOpenRestriction (M L) O.ι).symm ≪≫
    BettiPhaseGraph.extendCoeffPullbackIso O.ι h ≪≫
    Functor.isoWhiskerRight (arithmeticPullbackOpenRestriction (M R) O.ι) (extendCoeff O h)
  have : IsIso ((etaleModuleOpenRestriction O.ι R).map f) := localization_restriction_isIso O.ι F
  have : IsIso ((etaleModuleOpenRestriction O.ι L).map ((E).map f)) :=
    (NatIso.isIso_map_iff u f).mpr (Functor.map_isIso (extendCoeff O h) _)
  exact Functor.map_isIso (extensionByZero O.ι L) _

/-- An isomorphism of open parts compatible with their maps into the
original sheaf. It is defined on every coefficient sheaf at once. -/
private def openPartBaseChange : (part R) ⋙ (E) ≅ (E) ⋙ (part L) := by
  let H := (part R) ⋙ (E)
  let a := Functor.whiskerLeft H (eps L)
  let b := Functor.whiskerRight (Functor.whiskerRight (eps R) (E)) (part L)
  have : ∀ F, IsIso (a.app F) := fun F ↦ supportedPart O h F
  have : ∀ F, IsIso (b.app F) := fun F ↦ restrictPart O h F
  letI : IsIso a := NatIso.isIso_of_isIso_app _
  letI : IsIso b := NatIso.isIso_of_isIso_app _
  exact (asIso a).symm ≪≫ asIso b

@[reassoc] private theorem openPartBaseChange_counit (F : Sh R) :
    (openPartBaseChange O h).hom.app F ≫ (eps L).app ((E).obj F) = (E).map ((eps R).app F) := by
  let v := (E).map ((eps R).app F)
  have := supportedPart O h F
  change _ ≫ _ = v
  apply (cancel_epi ((eps L).app ((E).obj ((part R).obj F)))).mp
  rw [← Category.assoc]
  have square : (eps L).app ((E).obj ((part R).obj F)) ≫ (openPartBaseChange O h).hom.app F =
      (part L).map v := by
    dsimp only [openPartBaseChange,Iso.trans_hom,NatTrans.comp_app]
    simp [v]
  rw [square]
  exact (eps L).naturality v

private def boundaryComparisonApp (F : Sh R) :
    (E).obj ((constructibleBoundaryFunctor (R := R) O).obj F) ≅
      (constructibleBoundaryFunctor (R := L) O).obj ((E).obj F) :=
  PreservesCokernel.iso (E) ((eps R).app F) ≪≫
    cokernel.mapIso _ _ ((openPartBaseChange O h).app F) (Iso.refl _)
      (by rw [Iso.refl_hom,Category.comp_id,Iso.app_hom]; exact (openPartBaseChange_counit O h F).symm)

@[reassoc] private theorem boundaryComparisonApp_projection (F : Sh R) :
    (E).map (cokernel.π ((eps R).app F)) ≫ (boundaryComparisonApp O h F).hom =
      cokernel.π ((eps L).app ((E).obj F)) := by
  let v := (eps R).app F
  have eq : (E).map (cokernel.π v) ≫ (PreservesCokernel.iso (E) v).hom = cokernel.π ((E).map v) := by
    apply (cancel_mono (PreservesCokernel.iso (E) v).inv).mp
    rw [Category.assoc,Iso.hom_inv_id,Category.comp_id,PreservesCokernel.iso_inv,π_comp_cokernelComparison]
  dsimp only [boundaryComparisonApp,Iso.trans_hom]
  rw [← Category.assoc,eq]
  simp [v,cokernel.map]

/-- Changing the coefficients of the boundary quotient commutes with all the sheaf maps
in the coefficient tower. -/
private def boundaryPartBaseChange : (constructibleBoundaryFunctor (R := R) O) ⋙ (E) ≅
    (E) ⋙ (constructibleBoundaryFunctor (R := L) O) := by
  refine NatIso.ofComponents (boundaryComparisonApp O h) ?_
  intro F G u
  apply (cancel_epi ((E).map (cokernel.π ((eps R).app F)))).mp
  change (E).map _ ≫ (E).map ((constructibleBoundaryFunctor O).map u) ≫ _ = _
  rw [← Category.assoc,← Functor.map_comp]
  dsimp only [constructibleBoundaryFunctor]
  rw [cokernel.π_desc,Functor.map_comp,Category.assoc,boundaryComparisonApp_projection,
    ← Category.assoc _ (boundaryComparisonApp O h F).hom _,boundaryComparisonApp_projection]
  simp [constructibleBoundaryFunctor,cokernel.map]

private def pairBaseChange (P : Sh R ⥤ Sh L) [PreservesColimitsOfSize.{0,0} P] [P.PreservesZeroMorphisms] {A B : Sh R ⥤ Sh R} {A' B' : Sh L ⥤ Sh L}
    (a : A ⋙ P ≅ P ⋙ A') (b : B ⋙ P ≅ P ⋙ B') :
    constructiblePairFunctor A B ⋙ P ≅ P ⋙ constructiblePairFunctor A' B' := by
  have : PreservesBinaryBiproducts P := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  refine NatIso.ofComponents (fun F ↦ P.mapBiprod _ _ ≪≫ biprod.mapIso (a.app F) (b.app F)) ?_
  intro F G h
  have ha := a.hom.naturality h
  have hb := b.hom.naturality h
  dsimp only [Functor.comp_map] at ha hb
  apply biprod.hom_ext
  · simp [constructiblePairFunctor,Category.assoc]
    rw [← Category.assoc,← Functor.map_comp,biprod.map_fst,Functor.map_comp,Category.assoc,ha]
  · simp [constructiblePairFunctor,Category.assoc]
    rw [← Category.assoc,← Functor.map_comp,biprod.map_snd,Functor.map_comp,Category.assoc,hb]

/-- Changing coefficients commutes with an open and its closed complement. -/
private def constructibleBranchBaseChange {A B : Sh R ⥤ Sh R} {A' B' : Sh L ⥤ Sh L}
    (a : A ⋙ (E) ≅ (E) ⋙ A') (b : B ⋙ (E) ≅ (E) ⋙ B') :
    constructibleOpenFunctor O A B ⋙ (E) ≅ (E) ⋙ constructibleOpenFunctor O A' B' :=
  pairBaseChange (E)
    ((Functor.associator ..) ≪≫ Functor.isoWhiskerLeft A (openPartBaseChange O h) ≪≫
      (Functor.associator ..).symm ≪≫ Functor.isoWhiskerRight a (part L) ≪≫ Functor.associator ..)
    ((Functor.associator ..) ≪≫ Functor.isoWhiskerLeft B (boundaryPartBaseChange O h) ≪≫
      (Functor.associator ..).symm ≪≫ Functor.isoWhiskerRight b (constructibleBoundaryFunctor O) ≪≫ Functor.associator ..)

private def selectExtendCoeff (T : OpenClosedCut X) :
    T.selector R ⋙ (E) ≅ (E) ⋙ T.selector L := by
  change T.select R (𝟭 _) 0 ⋙ (E) ≅ (E) ⋙ T.select L (𝟭 _) 0
  induction T with
  | retain => exact (E).leftUnitor ≪≫ (E).rightUnitor.symm
  | discard =>
    have left (F : Sh R) := (E).map_isZero (((evaluation (Sh R) (Sh R)).obj F).map_isZero (isZero_zero _))
    have right (F : Sh R) := ((evaluation (Sh L) (Sh L)).obj ((E).obj F)).map_isZero (isZero_zero _)
    exact NatIso.ofComponents (fun F ↦ (left F).iso (right F)) fun {F G} _ ↦ (left F).eq_of_src _ _
  | branch U l r hl hr => exact constructibleBranchBaseChange U h hl hr

/-- Every prescribed open/closed selector commutes with arbitrary scalar
extension. Its naturality includes all transitions of a coefficient diagram. -/
def selectorExtendCoeffIso (T : OpenClosedCut X) :
    T.selector R ⋙ extendCoeff X h ≅ extendCoeff X h ⋙ T.selector L :=
  selectExtendCoeff h T

end DimensionGrowth.Fourier
