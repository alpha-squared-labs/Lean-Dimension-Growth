/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperExtensionByZero
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteDirectImageDeck

/-! Deck transport for direct image across a cartesian open. The
extension-by-zero adjunction reduces the compact comparison to its values
on the open. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {U X V Y : Scheme.{0}} {j : U ⟶ X} {i : V ⟶ Y} [IsOpenImmersion j] [IsOpenImmersion i]
  {v : V ⟶ U} {f : Y ⟶ X} (sq : IsPullback v i j f) {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "pf" g:arg => etaleModuleDirectImage g R
local notation "res" g:arg => etaleModuleOpenRestriction g R
local notation "ext" g:arg => extensionByZero g R

/-- The map on the open that determines proper direct image of extension by zero. -/
def properDirectImageOpenUnit (F : Sheaf V.smallEtaleTopology M) :
    (pf v).obj F ⟶ (res j).obj ((pf f).obj ((ext i).obj F)) :=
  (pf v).map ((extensionByZeroAdjunction i).unit.app F) ≫
    ((directImageOpenRestriction (R := R) sq).app ((ext i).obj F)).inv

section Proper
variable [UniversallyClosed f]

theorem properDirectImageExtensionByZeroIso_adjunct (F : Sheaf V.smallEtaleTopology M) :
    (extensionByZeroAdjunction j).homEquiv _ _ (properDirectImageExtensionByZeroIso sq F).hom =
      properDirectImageOpenUnit sq F :=
  ((extensionByZeroAdjunction j).homEquiv _ _).apply_symm_apply _

/-- For arbitrary maps downstairs on the open and on the compactification,
the extension-by-zero comparison commutes precisely when the square of
their restrictions does. -/
theorem properDirectImageExtensionByZeroIso_comm_iff {F G : Sheaf V.smallEtaleTopology M}
    (u : (pf v).obj F ⟶ (pf v).obj G)
    (w : (pf f).obj ((ext i).obj F) ⟶ (pf f).obj ((ext i).obj G)) :
    (ext j).map u ≫ (properDirectImageExtensionByZeroIso sq G).hom =
        (properDirectImageExtensionByZeroIso sq F).hom ≫ w ↔
      u ≫ properDirectImageOpenUnit sq G =
        properDirectImageOpenUnit sq F ≫ (res j).map w := by
  rw [← (extensionByZeroAdjunction j).homEquiv_naturality_left_square_iff,
    properDirectImageExtensionByZeroIso_adjunct,properDirectImageExtensionByZeroIso_adjunct]

end Proper

section Deck
variable (a : V ≅ V) (b : Y ≅ Y) (hi : a.hom ≫ i = i ≫ b.hom)
variable (ha : a.hom ≫ v = v) (hb : b.hom ≫ f = f)

/-- A deck automorphism restricted to the open and its extension give
the same postcomposed étale neighbourhood. -/
def openDeckNeighbourhood (W : V.Etale) :
    (openSite i).obj ((openSite a.hom).obj W) ≅
      (openSite b.hom).obj ((openSite i).obj W) :=
  MorphismProperty.Over.isoMk (Iso.refl W.left) (by
    change 𝟙 _ ≫ (W.hom ≫ i) ≫ b.hom = (W.hom ≫ a.hom) ≫ i
    simp only [Category.id_comp,Category.assoc,hi])

def openDeckSiteIso :
    openSite a.hom ⋙ openSite i ≅ openSite i ⋙ openSite b.hom :=
  NatIso.ofComponents (openDeckNeighbourhood a b hi) fun g ↦ by
    apply MorphismProperty.Over.Hom.ext
    change g.left ≫ 𝟙 _ = 𝟙 _ ≫ g.left
    simp

/-- Restricting the compact deck inverse image to the open recovers
the inverse image along the open deck. -/
def openDeckRestriction :
    isoRestriction b M ⋙ res i ≅ res i ⋙ isoRestriction a M := by
  letI := Functor.isContinuous_comp (openSite i) (openSite b.hom)
    V.smallEtaleTopology Y.smallEtaleTopology Y.smallEtaleTopology
  let l := Functor.sheafPushforwardContinuousComp' (openDeckSiteIso a b hi) M
    V.smallEtaleTopology V.smallEtaleTopology Y.smallEtaleTopology
  let r := Functor.sheafPushforwardContinuousComp (openSite i) (openSite b.hom) M
    V.smallEtaleTopology Y.smallEtaleTopology Y.smallEtaleTopology
  exact r ≪≫ l.symm

/-- The two paths from the deck translate of the open pullback to the
compact pullback agree as morphisms of étale neighbourhoods. -/
theorem cartesianDeckNeighbourhood (W : U.Etale) :
    (openDeckNeighbourhood a b hi ((etaleBaseChange v).obj W)).hom ≫
        (openSite b.hom).map (openCartesianObject sq W).hom ≫
          (deckNeighbourhood f b hb ((openSite j).obj W)).hom =
      (openSite i).map (deckNeighbourhood v a ha W).hom ≫ (openCartesianObject sq W).hom := by
  let p := (IsPullback.of_hasPullback W.hom v).paste_vert sq
  let s := deckNeighbourhood v a ha W
  let t := deckNeighbourhood f b hb ((openSite j).obj W)
  have hf : p.isoPullback.hom ≫ pullback.fst ((openSite j).obj W).hom f = pullback.fst W.hom v :=
    p.isoPullback_hom_fst
  have hs : p.isoPullback.hom ≫ pullback.snd ((openSite j).obj W).hom f = pullback.snd W.hom v ≫ i :=
    p.isoPullback_hom_snd
  apply MorphismProperty.Over.Hom.ext
  change 𝟙 _ ≫ p.isoPullback.hom ≫ t.hom.left = s.hom.left ≫ p.isoPullback.hom
  rw [Category.id_comp]
  apply pullback.hom_ext
  · simp only [Category.assoc,deckNeighbourhood_fst,hf,t,s]
  · simp only [Category.assoc,deckNeighbourhood_snd,t,s]
    rw [← Category.assoc p.isoPullback.hom,hs,deckNeighbourhood_snd_assoc]
    simp only [Category.assoc,hi]

theorem directImageOpenRestriction_app (G : Sheaf Y.smallEtaleTopology M) (W : U.Etaleᵒᵖ) :
    ((directImageOpenRestriction (R := R) sq).hom.app G).hom.app W =
      G.obj.map (openCartesianObject sq W.unop).hom.op := by
  simp [directImageOpenRestriction,openCartesianSiteIso]
  exact Category.id_comp _

theorem openDeckRestriction_app (G : Sheaf Y.smallEtaleTopology M) (W : V.Etaleᵒᵖ) :
    ((openDeckRestriction (R := R) a b hi).hom.app G).hom.app W =
      G.obj.map (openDeckNeighbourhood a b hi W.unop).hom.op := by
  simp [openDeckRestriction,openDeckSiteIso]
  exact Category.id_comp _

/-- The comparison with extension by zero chosen by the prescribed
restriction of the two deck maps to the open. -/
def openDeckExtensionIso (F : Sheaf V.smallEtaleTopology M) :
    (ext i).obj ((isoRestriction a M).obj F) ≅ (isoRestriction b M).obj ((ext i).obj F) := by
  let A := isoRestriction a M
  let B := isoRestriction b M
  let E := ext i
  let adj := extensionByZeroAdjunction (R := R) i
  let G := B.obj (E.obj F)
  let sq' : IsPullback a.hom i i b.hom := IsPullback.of_horiz_isIso ⟨hi⟩
  let e : G ≅ E.obj (A.obj F) :=
    ((arithmeticPullbackOpenRestriction M b.hom).app _).symm ≪≫
      (extensionByZeroArithmeticIso sq' R).app F ≪≫
      E.mapIso ((arithmeticPullbackOpenRestriction M a.hom).app F)
  have : IsIso (adj.counit.app G) :=
    extensionByZeroCounit_isIso_of_boundary i G fun x hx ↦
      (extensionByZero_boundary i (A.obj F) x hx).of_iso
        ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.mapIso e)
  have : IsIso (adj.unit.app F) := localizationUnitIso i F
  let u := A.mapIso (asIso (adj.unit.app F)) ≪≫ ((openDeckRestriction a b hi).app (E.obj F)).symm
  exact E.mapIso u ≪≫ asIso (adj.counit.app G)

theorem openDeckExtensionIso_adjunct (F : Sheaf V.smallEtaleTopology M) :
    (extensionByZeroAdjunction i).homEquiv _ _ (openDeckExtensionIso a b hi F).hom =
      (isoRestriction a M).map ((extensionByZeroAdjunction i).unit.app F) ≫
        (openDeckRestriction a b hi).inv.app ((ext i).obj F) :=
  ((extensionByZeroAdjunction i).homEquiv _ _).apply_symm_apply _

/-- The extension of a coefficient map along the deck identifications
restricts to the original map on the open. -/
theorem openDeckExtensionIso_restrict {F G : Sheaf V.smallEtaleTopology M}
    (u : (isoRestriction a M).obj F ⟶ G) :
    (isoRestriction a M).map ((extensionByZeroAdjunction i).unit.app F) ≫
        (openDeckRestriction a b hi).inv.app ((ext i).obj F) ≫
        (res i).map ((openDeckExtensionIso a b hi F).inv ≫ (ext i).map u) =
      u ≫ (extensionByZeroAdjunction i).unit.app G := by
  let e := openDeckExtensionIso a b hi F
  let adj := extensionByZeroAdjunction (R := R) i
  rw [← Category.assoc,← openDeckExtensionIso_adjunct]
  calc
    _ = adj.homEquiv _ _ (e.hom ≫ e.inv ≫ (ext i).map u) :=
      (adj.homEquiv_naturality_right e.hom (e.inv ≫ (ext i).map u)).symm
    _ = adj.homEquiv _ _ ((ext i).map u) := by rw [Iso.hom_inv_id_assoc]
    _ = _ := (adj.unit.naturality u).symm

/-- On the base open, the compact direct-image deck is the open deck
after identifying the two cartesian restrictions. -/
theorem directImageOpenRestriction_deck (G : Sheaf Y.smallEtaleTopology M) :
    (res j).map ((directImageDeckComparison f b hb M).hom.app G) ≫
        (directImageOpenRestriction sq).hom.app ((isoRestriction b M).obj G) ≫
          (pf v).map ((openDeckRestriction a b hi).hom.app G) =
      (directImageOpenRestriction sq).hom.app G ≫
        (directImageDeckComparison v a ha M).hom.app ((res i).obj G) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  change ((directImageDeckComparison f b hb M).hom.app G).hom.app ((openSite j).op.obj W) ≫
    ((directImageOpenRestriction sq).hom.app ((isoRestriction b M).obj G)).hom.app W ≫
    ((openDeckRestriction a b hi).hom.app G).hom.app ((etaleBaseChange v).op.obj W) =
    ((directImageOpenRestriction sq).hom.app G).hom.app W ≫
    ((directImageDeckComparison v a ha M).hom.app ((res i).obj G)).hom.app W
  rw [directImageDeckComparison_app,directImageOpenRestriction_app,openDeckRestriction_app,
    directImageOpenRestriction_app,directImageDeckComparison_app]
  change G.obj.map _ ≫ G.obj.map ((openSite b.hom).map _).op ≫ G.obj.map _ =
    G.obj.map _ ≫ G.obj.map ((openSite i).map _).op
  have h := cartesianDeckNeighbourhood sq a b hi ha hb W.unop
  simpa only [op_comp,Functor.map_comp,Category.assoc,Functor.op_obj,Opposite.unop_op,
    Quiver.Hom.unop_op] using
    congrArg (fun h : _ ⟶ _ ↦ G.obj.map h.op) h

/-- If the open and compact coefficient maps agree on the open, then
the proper extension-by-zero comparison intertwines their deck actions. -/
theorem properDirectImageExtensionByZeroIso_deck [UniversallyClosed f]
    {F G : Sheaf V.smallEtaleTopology M}
    (u : (isoRestriction a M).obj F ⟶ G)
    (w : (isoRestriction b M).obj ((ext i).obj F) ⟶ (ext i).obj G)
    (onOpen : (isoRestriction a M).map ((extensionByZeroAdjunction i).unit.app F) ≫
        (openDeckRestriction a b hi).inv.app ((ext i).obj F) ≫ (res i).map w =
      u ≫ (extensionByZeroAdjunction i).unit.app G) :
    (ext j).map ((directImageDeckComparison v a ha M).hom.app F ≫ (pf v).map u) ≫
        (properDirectImageExtensionByZeroIso sq G).hom =
      (properDirectImageExtensionByZeroIso sq F).hom ≫
        (directImageDeckComparison f b hb M).hom.app ((ext i).obj F) ≫ (pf f).map w := by
  let c := directImageOpenRestriction (R := R) sq
  let t := openDeckRestriction (R := R) a b hi
  let δ := directImageDeckComparison v a ha M
  let β := directImageDeckComparison f b hb M
  let η := (extensionByZeroAdjunction (R := R) i).unit
  let EF := (ext i).obj F
  let EG := (ext i).obj G
  let B := isoRestriction b M
  let A := isoRestriction a M
  have n : (res j).map ((pf f).map w) ≫ (c.app EG).hom =
      (c.app (B.obj EF)).hom ≫ (pf v).map ((res i).map w) := c.hom.naturality w
  have d : (res j).map (β.hom.app EF) ≫ (c.app (B.obj EF)).hom =
      ((c.app EF).hom ≫ δ.hom.app ((res i).obj EF)) ≫ (pf v).map (t.inv.app EF) := by
    apply (Iso.eq_comp_inv ((pf v).mapIso (t.app EF))).mpr
    rw [Category.assoc]
    exact directImageOpenRestriction_deck sq a b hi ha hb EF
  have ηδ : (pf v).map (η.app F) ≫ δ.hom.app ((res i).obj EF) =
      δ.hom.app F ≫ (pf v).map (A.map (η.app F)) := δ.hom.naturality _
  rw [properDirectImageExtensionByZeroIso_comm_iff]
  change (δ.hom.app F ≫ (pf v).map u) ≫ (pf v).map (η.app G) ≫ (c.app EG).inv =
    ((pf v).map (η.app F) ≫ (c.app EF).inv) ≫ (res j).map (β.hom.app EF ≫ (pf f).map w)
  apply (cancel_mono (c.app EG).hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,Functor.map_comp]
  rw [n,← Category.assoc ((res j).map (β.hom.app EF)),d]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rw [← Category.assoc ((pf v).map (η.app F)),ηδ,Category.assoc]
  simp only [← Functor.map_comp]
  exact congrArg (fun z ↦ δ.hom.app F ≫ (pf v).map z) onOpen.symm

/-- Proper direct image of extension by zero is deck-equivariant for
every coefficient map on the open, with its induced compact coefficient map. -/
theorem properDirectImageExtensionByZeroIso_deckMap [UniversallyClosed f]
    {F G : Sheaf V.smallEtaleTopology M} (u : (isoRestriction a M).obj F ⟶ G) :
    (ext j).map ((directImageDeckComparison v a ha M).hom.app F ≫ (pf v).map u) ≫
        (properDirectImageExtensionByZeroIso sq G).hom =
      (properDirectImageExtensionByZeroIso sq F).hom ≫
        (directImageDeckComparison f b hb M).hom.app ((ext i).obj F) ≫
          (pf f).map ((openDeckExtensionIso a b hi F).inv ≫ (ext i).map u) :=
  properDirectImageExtensionByZeroIso_deck sq a b hi ha hb u _ (openDeckExtensionIso_restrict a b hi u)

end Deck
end DimensionGrowth.EtaleCompactSections
