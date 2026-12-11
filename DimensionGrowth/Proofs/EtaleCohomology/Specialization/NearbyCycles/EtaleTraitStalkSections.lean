/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperBaseChangeFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitSpecialization

/-! The specialization of geometric étale stalks along a strictly local
scheme is computed by taking global sections on that scheme and then
taking their germs at the geometric generic point (SGA 7 I, Exp. I, §2).
In particular this applies directly to a higher direct-image sheaf on
the original parameter space. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleSpecialization
open EtaleCompactSections EtaleCompactSections.HenselianPoint EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def pointFibreIso {X S : Scheme.{0}} (j : X ⟶ S) {E : Type} [Field E] [IsSepClosed E]
    (a : Spec (.of E) ⟶ X) :
    etaleBaseChange j ⋙ (Scheme.pointSmallEtale a).fiber ≅ (Scheme.pointSmallEtale (a ≫ j)).fiber :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (MorphismProperty.Over.pullbackCompForgetIso (P := @Etale) (Q := ⊤) j) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (Scheme.Etale.forget S)
      ((Over.mapPullbackAdj j).compCoyonedaIso.app (op (Over.mk a))).symm

private theorem pointFibreIso_hom_left {X S : Scheme.{0}} (j : X ⟶ S) {E : Type} [Field E] [IsSepClosed E]
    (a : Spec (.of E) ⟶ X) (V : S.Etale) (b : (Scheme.pointSmallEtale a).fiber.obj ((etaleBaseChange j).obj V)) :
    ((pointFibreIso j a).hom.app V b).left = b.left ≫ pullback.fst V.hom j := by
  have h : (pointFibreIso j a).hom.app V =
      (coyoneda.obj (op (Over.mk a))).map
        ((MorphismProperty.Over.pullbackCompForgetIso (P := @Etale) (Q := ⊤) j).hom.app V) ≫
      ((Over.mapPullbackAdj j).homEquiv (Over.mk a) ((Scheme.Etale.forget S).obj V)).symm.toIso.hom :=
    (Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.id_comp _))
  rw [h]
  exact congrArg (· ≫ pullback.fst V.hom j) (Comma.comp_left.trans (Category.comp_id _))

variable {R : Type} [CommRing R] {A : CommRingCat.{0}} [HenselianLocalRing A]
  [IsSepClosed (IsLocalRing.ResidueField A)] {S : Scheme.{0}} (j : Spec A ⟶ S)
  {E : Type} [Field E] [IsSepClosed E] (η : Spec (.of E) ⟶ Spec A)
local notation "M" => ModuleCat.{0} R
local notation "s" => localClosedPoint A
local notation "B" => baseObject (Spec A)
local notation "Γ" => (sheafSections (Spec A).smallEtaleTopology M).obj (op B)
local notation "res" => arithmeticPullback j M

/-- The original closed stalk is the module of sections of its inverse
image on the entire strict local base. -/
def closedStalkTraitSections : (Scheme.pointSmallEtale (s ≫ j)).sheafFiber (A := M) ≅ (res) ⋙ (Γ) :=
  (arithmeticPullbackStalk j M s).symm ≪≫ Functor.isoWhiskerLeft (res) (strictLocalSections A)

set_option maxHeartbeats 600000 in
/-- Sending a section on the strictly local base to its germ at the
chosen lift computes the original sheaf-stalk specialization. -/
theorem stalkMap_through_traitSections (T : Sheaf S.smallEtaleTopology M) :
    stalkMap j η T ≫ (arithmeticPullbackStalk j M η).inv.app T =
      (closedStalkTraitSections (R := R) j).hom.app T ≫
        (Scheme.pointSmallEtale η).toPresheafFiber B (Over.homMk η (Category.comp_id _)) ((res).obj T).obj := by
  let F := (res).obj T
  let basePt {K : Type} [Field K] [IsSepClosed K] (a : Spec (.of K) ⟶ Spec A) :
      (Scheme.pointSmallEtale a).fiber.obj B := Over.homMk a (Category.comp_id _)
  let sc := (strictLocalSections (R := R) A).app F
  have ec : sc.inv = (Scheme.pointSmallEtale s).toPresheafFiber B (basePt s) F.obj := by
    simp [sc, strictLocalSections, basePt]
  apply (Scheme.pointSmallEtale (s ≫ j)).presheafFiber_hom_ext
  intro V x
  let W := (etaleBaseChange j).obj V
  let l : B ⟶ W := MorphismProperty.Over.homMk
    (pullback.lift (lift j V x) (𝟙 _) (by simpa using (lift_spec j V x).1)) (pullback.lift_snd ..)
  have ep {K : Type} [Field K] [IsSepClosed K] (a : Spec (.of K) ⟶ Spec A)
      (z : (Scheme.pointSmallEtale (a ≫ j)).fiber.obj V) (hz : a ≫ lift j V x = z.left) :
      (pointFibreIso j a).inv.app V z = (Scheme.pointSmallEtale a).fiber.map l (basePt a) := by
    apply ((pointFibreIso j a).app V).toEquiv.symm_apply_eq.mpr
    change z = (pointFibreIso j a).hom.app V _
    apply Over.OverMorphism.ext
    rw [pointFibreIso_hom_left]
    change z.left = (a ≫ pullback.lift _ _ _) ≫ _
    rw [Category.assoc, pullback.lift_fst, hz]
  let y := (point j η).hom.app V x
  have c := ep s x (lift_spec j V x).2
  have g := ep η y rfl
  let Tunit := (((etaleBaseChange j).sheafAdjunctionContinuous M S.smallEtaleTopology (Spec A).smallEtaleTopology).unit.app T).hom.app (op V)
  have germ {K : Type} [Field K] [IsSepClosed K] (a : Spec (.of K) ⟶ Spec A)
      (z : (Scheme.pointSmallEtale (a ≫ j)).fiber.obj V) :
      (Scheme.pointSmallEtale (a ≫ j)).toPresheafFiber V z T.obj ≫ (arithmeticPullbackStalk j M a).inv.app T =
      Tunit ≫ (Scheme.pointSmallEtale a).toPresheafFiber W ((pointFibreIso j a).inv.app V z) F.obj :=
    (Scheme.pointSmallEtale a).toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app (etaleBaseChange j) (pointFibreIso j a) M T V z
  have sp : (Scheme.pointSmallEtale (s ≫ j)).toPresheafFiber V x T.obj ≫ stalkMap j η T =
      (Scheme.pointSmallEtale (η ≫ j)).toPresheafFiber V y T.obj := by
    change _ ≫ (point j η).presheafFiber.app T.obj = _
    simp only [GrothendieckTopology.Point.Hom.presheafFiber_app,
      GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc, y]
  let sectionMap := Tunit ≫ F.obj.map l.op
  have throughBase {K : Type} [Field K] [IsSepClosed K] (a : Spec (.of K) ⟶ Spec A)
      (z : (Scheme.pointSmallEtale (a ≫ j)).fiber.obj V)
      (h : (pointFibreIso j a).inv.app V z = (Scheme.pointSmallEtale a).fiber.map l (basePt a)) :
      (Scheme.pointSmallEtale (a ≫ j)).toPresheafFiber V z T.obj ≫ (arithmeticPullbackStalk j M a).inv.app T =
      sectionMap ≫ (Scheme.pointSmallEtale a).toPresheafFiber B (basePt a) F.obj := by
    rw [germ a z, h, ← (Scheme.pointSmallEtale a).toPresheafFiber_w l (basePt a)]
    exact (Category.assoc ..).symm
  have closed : ((Scheme.pointSmallEtale (s ≫ j)).toPresheafFiber V x T.obj ≫
      (arithmeticPullbackStalk j M s).inv.app T) ≫ sc.hom = sectionMap := by
    rw [throughBase s x c, ← ec, Category.assoc, sc.inv_hom_id]
    exact Category.comp_id sectionMap
  let θ := (Scheme.pointSmallEtale (s ≫ j)).toPresheafFiber V x T.obj
  let bη := (Scheme.pointSmallEtale η).toPresheafFiber B (basePt η) F.obj
  change θ ≫ stalkMap j η T ≫ (arithmeticPullbackStalk j M η).inv.app T =
    θ ≫ ((arithmeticPullbackStalk j M s).inv.app T ≫ sc.hom) ≫ bη
  calc
    _ = (θ ≫ stalkMap j η T) ≫ (arithmeticPullbackStalk j M η).inv.app T := (Category.assoc ..).symm
    _ = sectionMap ≫ bη := (congrArg (· ≫ (arithmeticPullbackStalk j M η).inv.app T) sp).trans (throughBase η y g)
    _ = ((θ ≫ (arithmeticPullbackStalk j M s).inv.app T) ≫ sc.hom) ≫ bη := congrArg (· ≫ bη) closed.symm
    _ = _ := by simp only [Category.assoc]

section HigherDirectImage

variable {Y : Scheme.{0}} (π : Y ⟶ S) 
local notation "YT" => pullback π j
local notation "p" => pullback.snd π j
local notation "traitCoef" G:arg => (arithmeticPullback (pullback.fst π j) M).obj G
local notation "originalHigher" r:arg G:arg => ((push π R).rightDerived r).obj G
local notation "traitHigher" r:arg G:arg => ((push (p) R).rightDerived r).obj (traitCoef G)
local notation "traitComparison" r:arg G:arg => higher π j (pullback.fst π j) (p) pullback.condition G r
local notation "ΓY" => (sheafSections (YT).smallEtaleTopology M).obj (op (baseObject (YT)))
local notation "germ" => (Scheme.pointSmallEtale η).toPresheafFiber B (Over.homMk η (Category.comp_id _))

/-- Pull back the original higher direct image to the strict local base,
then evaluate the actual higher base-change morphism on global sections.
The target is the ordinary cohomology of the total space after base change. -/
def closedHigherStalkToTraitCohomology (G : Sheaf Y.smallEtaleTopology (ModuleCat.{0} R)) (q : ℕ) :
    (Scheme.pointSmallEtale (s ≫ j)).sheafFiber.obj (originalHigher q G) ⟶ ((ΓY).rightDerived q).obj (traitCoef G) :=
  (closedStalkTraitSections (R := R) j).hom.app (originalHigher q G) ≫ (Γ).map (traitComparison q G) ≫
    (strictLocalSections A).inv.app (traitHigher q G) ≫ (strictLocalHigherPush A (p) (traitCoef G) q).hom

/-- Specialization on the original higher direct-image sheaf commutes
with restriction through ordinary cohomology of the trait family. The
right hand side takes the germ of the higher direct image on the trait. -/
theorem higherStalkMap_through_traitCohomology (G : Sheaf Y.smallEtaleTopology (ModuleCat.{0} R)) (q : ℕ) :
    stalkMap j η (originalHigher q G) ≫ (arithmeticPullbackStalk j M η).inv.app (originalHigher q G) ≫
      (Scheme.pointSmallEtale η).sheafFiber.map (traitComparison q G) =
    closedHigherStalkToTraitCohomology j π G q ≫ (strictLocalHigherPush A (p) (traitCoef G) q).inv ≫
      (strictLocalSections A).hom.app (traitHigher q G) ≫ (germ) (traitHigher q G).obj := by
  rw [← Category.assoc, stalkMap_through_traitSections]
  simp only [closedHigherStalkToTraitCohomology, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_app_assoc]
  exact congrArg ((closedStalkTraitSections (R := R) j).hom.app (originalHigher q G) ≫ ·)
    ((Scheme.pointSmallEtale η).toPresheafFiber_naturality (traitComparison q G).hom B _)

end HigherDirectImage

end DimensionGrowth.EtaleSpecialization
