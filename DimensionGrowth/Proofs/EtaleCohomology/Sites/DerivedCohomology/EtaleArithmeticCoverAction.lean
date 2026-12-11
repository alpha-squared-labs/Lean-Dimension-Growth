/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleArithmeticPullback

/-! A deck isomorphism acts on geometric cohomology with coefficients
pulled back from the arithmetic scheme. Both the choice of coefficient
identification and naturality for a change of coefficient ring come
from the same inverse-image adjunction. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (f : X ⟶ Y) (a : X ≅ X) (ha : a.hom ≫ f = f)

include ha in
theorem inv_over : a.inv ≫ f = f :=
  (congrArg (a.inv ≫ ·) ha.symm).trans (by simp)

/-- The geometric base change of an arithmetic neighbourhood is stable
under the deck transformation. Its first projection is fixed. -/
def deckNeighbourhood (V : Y.Etale) :
    (openSite a.hom).obj ((etaleBaseChange f).obj V) ≅ (etaleBaseChange f).obj V := by
  let u := pullback.map V.hom f V.hom f (𝟙 V.left) a.hom (𝟙 Y) (by simp) (by simpa using ha.symm)
  let v := pullback.map V.hom f V.hom f (𝟙 V.left) a.inv (𝟙 Y) (by simp)
    (by simpa using (inv_over f a ha).symm)
  let i : pullback V.hom f ≅ pullback V.hom f := {
    hom := u
    inv := v
    hom_inv_id := by apply pullback.hom_ext <;> simp [u,v]
    inv_hom_id := by apply pullback.hom_ext <;> simp [u,v] }
  exact MorphismProperty.Over.isoMk i (by
    change u ≫ pullback.snd V.hom f = pullback.snd V.hom f ≫ a.hom
    simp [u])

@[reassoc] theorem deckNeighbourhood_fst (V : Y.Etale) :
    (deckNeighbourhood f a ha V).hom.left ≫ pullback.fst V.hom f = pullback.fst V.hom f := by
  simp [deckNeighbourhood]

@[reassoc] theorem deckNeighbourhood_snd (V : Y.Etale) :
    (deckNeighbourhood f a ha V).hom.left ≫ pullback.snd V.hom f = pullback.snd V.hom f ≫ a.hom :=
  MorphismProperty.Over.w _

def deckSiteIso : etaleBaseChange f ⋙ openSite a.hom ≅ etaleBaseChange f :=
  NatIso.ofComponents (deckNeighbourhood f a ha) fun {V W} g ↦ by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · change ((etaleBaseChange f).map g).left ≫ (deckNeighbourhood f a ha W).hom.left ≫ _ = _ ≫ _
      simp only [deckNeighbourhood_fst]
      change pullback.lift _ _ _ ≫ _ = ((deckNeighbourhood f a ha V).hom.left ≫ pullback.lift _ _ _) ≫ _
      simp [deckNeighbourhood_fst_assoc]
    · change (((etaleBaseChange f).map g).left ≫ (deckNeighbourhood f a ha W).hom.left) ≫ _ =
        ((deckNeighbourhood f a ha V).hom.left ≫ ((etaleBaseChange f).map g).left) ≫ _
      have base : ((etaleBaseChange f).map g).left ≫ pullback.snd W.hom f = pullback.snd V.hom f :=
        MorphismProperty.Over.w _
      simp only [Category.assoc, deckNeighbourhood_snd, base, ← Category.assoc ((etaleBaseChange f).map g).left]

local notation "JX" => X.smallEtaleTopology
local notation "JY" => Y.smallEtaleTopology
variable (A : Type*) [Category* A] [HasLimitsOfSize.{0,0} A] [HasColimitsOfSize.{0,0} A]
  [HasWeakSheafify X.smallEtaleTopology A]

/-- The canonical coefficient identification on any sheaf pulled back
from the quotient, obtained by identifying the right adjoints. -/
def deckArithmeticIso :
    arithmeticPullback f A ⋙ isoRestriction a A ≅ arithmeticPullback f A := by
  let adj := (etaleBaseChange f).sheafAdjunctionContinuous A JY JX
  let right := Functor.sheafPushforwardContinuousComp' (deckSiteIso f a.symm (inv_over f a ha))
    A JY JX JX
  exact ((adj.comp (isoRestrictionEquiv a A).toAdjunction).ofNatIsoRight right).leftAdjointUniq adj

set_option quotPrecheck false in
local notation "AB" => AddCommGrpCat.{0}
local notation "pb" => arithmeticPullback f AB
local notation "act" => isoRestriction a AB
set_option quotPrecheck false in
local notation "cst" => isoRestrictionConstant a AB (AddCommGrpCat.of (ULift.{0} ℤ))

/-- The actual additive operator in all geometric cohomological degrees.
It is natural for all maps of arithmetic abelian sheaves. -/
def deckCohomology (i : ℕ) : pb ⋙ Sheaf.functorH.{0} JX i ⟶ pb ⋙ Sheaf.functorH.{0} JX i where
  app F := AddCommGrpCat.ofHom ((Sheaf.H.map ((deckArithmeticIso f a ha AB).hom.app F) i).comp
    (Sheaf.H.pullback (act) cst ((pb).obj F) i))
  naturality {F G} v := by
    apply AddCommGrpCat.ext
    intro x
    let u := (deckArithmeticIso f a ha AB).hom
    let y := Sheaf.H.pullback (act) cst ((pb).obj F) i x
    change Sheaf.H.map (u.app G) i (Sheaf.H.pullback (act) cst ((pb).obj G) i
      (Sheaf.H.map ((pb).map v) i x)) = Sheaf.H.map ((pb).map v) i (Sheaf.H.map (u.app F) i y)
    rw [Sheaf.H.pullback_naturality]
    exact (Sheaf.H.map_comp_apply _ _ y).symm.trans
      ((congrArg (fun t ↦ Sheaf.H.map t i y) (u.naturality v)).trans (Sheaf.H.map_comp_apply _ _ y))

end DimensionGrowth.EtaleCompactSections
