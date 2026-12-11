/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleArithmeticCoverAction
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleStalkGalois

/-! The point action for a deck transformation with a semilinear fixed
geometric point. The coefficient descent is the same adjunction
isomorphism as in the global action on cohomology. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {X Y : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (a : X ≅ X) (s : Spec (.of Ω) ⟶ X) (h : Spec (.of Ω) ⟶ Spec (.of Ω))
  (fixed : s ≫ a.hom = h ≫ s)
local notation "Φ" => Scheme.pointSmallEtale s
local notation "JX" => X.smallEtaleTopology
local notation "JY" => Y.smallEtaleTopology

def deckMovedLift (V : X.Etale) (y : (Φ).fiber.obj V) :
    (Φ).fiber.obj ((openSite a.inv).obj V) :=
  Over.homMk (h ≫ y.left) (by
    have yw : y.left ≫ V.hom = s := Over.w y
    change (h ≫ y.left) ≫ V.hom ≫ a.inv = s
    rw [Category.assoc,← Category.assoc y.left,yw,← Category.assoc,← fixed,
      Category.assoc,Iso.hom_inv_id,Category.comp_id])

theorem deckMovedLift_natural {U V : X.Etale} (g : U ⟶ V) (y : (Φ).fiber.obj U) :
    (Φ).fiber.map ((openSite a.inv).map g) (deckMovedLift a s h fixed U y) =
      deckMovedLift a s h fixed V ((Φ).fiber.map g y) := by
  apply Over.OverMorphism.ext
  exact Category.assoc h y.left g.left

variable {A : Type*} [Category* A] [HasLimitsOfSize.{0,0} A] [HasColimitsOfSize.{0,0} A]
  [HasWeakSheafify X.smallEtaleTopology A]
local notation "R" => isoRestriction a A
local notation "θ" => (isoRestrictionEquiv a A).toAdjunction.unit
local notation "U'" U => Functor.obj (openSite a.inv) U

def deckStalkTransport (G : Sheaf JX A) :
    (Φ).sheafFiber.obj G ⟶ (Φ).sheafFiber.obj ((R).obj G) :=
  (Φ).presheafFiberDesc (fun V y ↦ ((θ).app G).hom.app (op V) ≫
    (Φ).toPresheafFiber (U' V) (deckMovedLift a s h fixed V y) ((R).obj G).obj) (by
      intro U V g y
      let germ := (Φ).toPresheafFiber (U' U) (deckMovedLift a s h fixed U y) ((R).obj G).obj
      have nat : G.obj.map g.op ≫ ((θ).app G).hom.app (op U) =
          ((θ).app G).hom.app (op V) ≫ ((R).obj G).obj.map ((openSite a.inv).map g).op :=
        ((θ).app G).hom.naturality g.op
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ germ) nat).trans
        ((Category.assoc _ _ _).trans (congrArg (((θ).app G).hom.app (op V) ≫ ·)
          (((Φ).toPresheafFiber_w ((openSite a.inv).map g) (deckMovedLift a s h fixed U y)
            ((R).obj G).obj).trans (congrArg (fun t ↦ (Φ).toPresheafFiber (U' V) t ((R).obj G).obj)
              (deckMovedLift_natural a s h fixed g y)))))))

omit [HasLimitsOfSize.{0,0} A] [HasWeakSheafify X.smallEtaleTopology A] in
theorem deckStalkTransport_germ (G : Sheaf JX A) (U : X.Etale) (y : (Φ).fiber.obj U) :
    (Φ).toPresheafFiber U y G.obj ≫ deckStalkTransport a s h fixed G =
      ((θ).app G).hom.app (op U) ≫ (Φ).toPresheafFiber (U' U) (deckMovedLift a s h fixed U y) ((R).obj G).obj :=
  (Φ).toPresheafFiber_presheafFiberDesc _ _ U y

variable (f : X ⟶ Y) (ha : a.hom ≫ f = f)
local notation "B" => etaleBaseChange f
local notation "pb" => arithmeticPullback f A
local notation "adj" => (etaleBaseChange f).sheafAdjunctionContinuous A JY JX
local notation "δ" => (deckArithmeticIso f a ha A).hom

/-- The descended action on a geometric fibre, using the canonical
sheaf descent map after the semilinear transport on the neighbourhoods. -/
def descendedDeckStalk (F : Sheaf JY A) : (Φ).sheafFiber.obj ((pb).obj F) ⟶ (Φ).sheafFiber.obj ((pb).obj F) :=
  deckStalkTransport a s h fixed ((pb).obj F) ≫ (Φ).sheafFiber.map ((δ).app F)

theorem deckArithmeticIso_unit_section (F : Sheaf JY A) (V : Y.Etale) :
    ((adj).unit.app F).hom.app (op V) ≫ ((θ).app ((pb).obj F)).hom.app (op ((B).obj V)) ≫
      ((δ).app F).hom.app (op (U' ((B).obj V))) =
    ((adj).unit.app F).hom.app (op V) ≫ ((pb).obj F).obj.map ((deckNeighbourhood f a.symm (inv_over f a ha) V).hom.op) := by
  let H := (pb).obj F
  let d := deckNeighbourhood f a.symm (inv_over f a ha) V
  let right := Functor.sheafPushforwardContinuousComp' (deckSiteIso f a.symm (inv_over f a ha)) A JY JX JX
  let adj' := ((adj).comp (isoRestrictionEquiv a A).toAdjunction).ofNatIsoRight right
  let eta := ((adj).unit.app F).hom.app (op V)
  let th := ((θ).app H).hom.app (op ((B).obj V))
  let u := (δ).app F
  have eq := congrArg (fun v : F ⟶ _ ↦ v.hom.app (op V)) (adj'.unit_leftAdjointUniq_hom_app (adj) F)
  have raw : eta ≫ th ≫ ((R).obj H).obj.map d.inv.op ≫ u.hom.app (op ((B).obj V)) = eta := by
    have unitR : adj'.unit.app F = ((adj).comp (isoRestrictionEquiv a A).toAdjunction).unit.app F ≫
        right.hom.app ((R).obj H) := rfl
    have rightAt : (right.hom.app ((R).obj H)).hom.app (op V) = ((R).obj H).obj.map d.inv.op := by
      dsimp only [right]
      erw [Functor.sheafPushforwardContinuousComp'_hom_app_hom_app]
      rfl
    change (adj'.unit.app F).hom.app (op V) ≫ u.hom.app (op ((B).obj V)) = eta at eq
    rw [unitR,Adjunction.comp_unit_app] at eq
    simpa only [ObjectProperty.FullSubcategory.comp_hom,NatTrans.comp_app,rightAt,
      Functor.sheafPushforwardContinuous_map_hom_app, Category.assoc] using eq
  apply (cancel_mono (H.obj.map d.inv.op)).mp
  have nat : u.hom.app (op (U' ((B).obj V))) ≫ H.obj.map d.inv.op =
      ((R).obj H).obj.map d.inv.op ≫ u.hom.app (op ((B).obj V)) := (u.hom.naturality d.inv.op).symm
  have round : H.obj.map d.hom.op ≫ H.obj.map d.inv.op = 𝟙 _ := by
    rw [← H.obj.map_comp, ← op_comp, Iso.inv_hom_id, op_id]
    exact H.obj.map_id _
  change (eta ≫ th ≫ u.hom.app _) ≫ H.obj.map d.inv.op = (eta ≫ H.obj.map d.hom.op) ≫ H.obj.map d.inv.op
  simp only [Category.assoc]
  exact (congrArg (fun z ↦ eta ≫ th ≫ z) nat).trans
    (raw.trans ((Category.comp_id eta).symm.trans (congrArg (eta ≫ ·) round.symm)))

theorem descendedDeckStalk_unit_germ (F : Sheaf JY A) (V : Y.Etale) (y : (Φ).fiber.obj ((B).obj V)) :
    ((adj).unit.app F).hom.app (op V) ≫ (Φ).toPresheafFiber ((B).obj V) y ((pb).obj F).obj ≫
      descendedDeckStalk a s h fixed f ha F =
    ((adj).unit.app F).hom.app (op V) ≫ (Φ).toPresheafFiber ((B).obj V)
      ((Φ).fiber.map (deckNeighbourhood f a.symm (inv_over f a ha) V).hom (deckMovedLift a s h fixed _ y))
      ((pb).obj F).obj := by
  let H := (pb).obj F
  let U := (B).obj V
  let moved := deckMovedLift a s h fixed U y
  let d := deckNeighbourhood f a.symm (inv_over f a ha) V
  let u := (δ).app F
  let eta := ((adj).unit.app F).hom.app (op V)
  let th := ((θ).app H).hom.app (op U)
  let tr := deckStalkTransport a s h fixed H
  have nat : (Φ).toPresheafFiber (U' U) moved ((R).obj H).obj ≫ (Φ).sheafFiber.map u =
      u.hom.app (op (U' U)) ≫ (Φ).toPresheafFiber (U' U) moved H.obj :=
    (Φ).toPresheafFiber_naturality u.hom _ moved
  calc
    _ = eta ≫ ((Φ).toPresheafFiber U y H.obj ≫ tr) ≫ (Φ).sheafFiber.map u := by
      simp only [Category.assoc]; rfl
    _ = (eta ≫ th ≫ u.hom.app (op (U' U))) ≫ (Φ).toPresheafFiber (U' U) moved H.obj := by
      rw [deckStalkTransport_germ]
      simp only [Category.assoc, nat, th, moved]
    _ = (eta ≫ H.obj.map d.hom.op) ≫ (Φ).toPresheafFiber (U' U) moved H.obj :=
      congrArg (· ≫ _) (deckArithmeticIso_unit_section a f ha F V)
    _ = _ := (Category.assoc _ _ _).trans (congrArg (eta ≫ ·) ((Φ).toPresheafFiber_w d.hom moved H.obj))

variable (p : Spec (.of Ω) ⟶ Y) (proj : s ≫ f = p)
local notation "Ψ" => Scheme.pointSmallEtale p

/-- Lifting an arithmetic neighbourhood of the projected point to
the geometric base uses the universal property of the actual pullback. -/
def arithmeticPointLift (V : Y.Etale) (x : (Ψ).fiber.obj V) : (Φ).fiber.obj ((B).obj V) :=
  Over.homMk (pullback.lift x.left s ((Over.w x).trans proj.symm)) (pullback.lift_snd ..)

def arithmeticPointFiberIso : B ⋙ (Φ).fiber ≅ (Ψ).fiber :=
  NatIso.ofComponents (fun V ↦ Equiv.toIso {
    toFun := fun x ↦ Over.homMk (x.left ≫ pullback.fst V.hom f) (by
      have hx : x.left ≫ pullback.snd V.hom f = s := Over.w x
      change (x.left ≫ pullback.fst V.hom f) ≫ V.hom = p
      rw [Category.assoc,pullback.condition,← Category.assoc,hx,proj])
    invFun := arithmeticPointLift s f p proj V
    left_inv := fun x ↦ by
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · exact pullback.lift_fst ..
      · exact (pullback.lift_snd ..).trans (Over.w x).symm
    right_inv := fun x ↦ Over.OverMorphism.ext (pullback.lift_fst x.left s ((Over.w x).trans proj.symm)) }) (by
      intro V W g
      ext x
      apply Over.OverMorphism.ext
      change (x.left ≫ ((B).map g).left) ≫ pullback.fst W.hom f =
        (x.left ≫ pullback.fst V.hom f) ≫ g.left
      simp only [Category.assoc]
      change x.left ≫ pullback.lift _ _ _ ≫ _ = _
      rw [pullback.lift_fst])

/-- Comparison with the arithmetic stalk, using the specified equality
between the projected point and the point in the arithmetic model. -/
def arithmeticPointStalkIso : pb ⋙ (Φ).sheafFiber ≅ (Ψ).sheafFiber :=
  (Φ).sheafPullbackCompSheafFiberIso («Ψ» := Ψ) (B) (arithmeticPointFiberIso s f p proj) A

variable (u : Scheme.pointSmallEtale p ⟶ Scheme.pointSmallEtale p)
  (moves : ∀ (V : Y.Etale) (y : (Scheme.pointSmallEtale p).fiber.obj V), (u.hom.app V y).left = h ≫ y.left)

include moves in
theorem arithmeticPointLift_move (V : Y.Etale) (y : (Ψ).fiber.obj V) :
    (Φ).fiber.map (deckNeighbourhood f a.symm (inv_over f a ha) V).hom
      (deckMovedLift a s h fixed _ (arithmeticPointLift s f p proj V y)) =
    arithmeticPointLift s f p proj V (u.hom.app V y) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change ((h ≫ pullback.lift _ _ _) ≫ (deckNeighbourhood f a.symm (inv_over f a ha) V).hom.left) ≫ _ =
      pullback.lift _ _ _ ≫ _
    rw [pullback.lift_fst, Category.assoc,deckNeighbourhood_fst,Category.assoc,pullback.lift_fst,moves]
  · exact (Over.w _).trans (Over.w _).symm

include moves in
/-- The descended geometric action on the actual inverse-image stalk
intertwines precomposition by the specified arithmetic point action on
every sheaf, including each finite coefficient sheaf. -/
theorem descendedDeckStalk_arithmetic (F : Sheaf JY A) :
    (arithmeticPointStalkIso (A := A) s f p proj).inv.app F ≫ descendedDeckStalk a s h fixed f ha F =
      u.sheafFiber.app F ≫ (arithmeticPointStalkIso (A := A) s f p proj).inv.app F := by
  let j := (arithmeticPointStalkIso (A := A) s f p proj).inv.app F
  apply (Ψ).presheafFiber_hom_ext
  intro V y
  have invGerm (x : (Ψ).fiber.obj V) : (Ψ).toPresheafFiber V x F.obj ≫ j =
      ((adj).unit.app F).hom.app (op V) ≫
        (Φ).toPresheafFiber ((B).obj V) (arithmeticPointLift s f p proj V x) ((pb).obj F).obj :=
    (Φ).toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app (B) (arithmeticPointFiberIso s f p proj) A F V x
  change (Ψ).toPresheafFiber V y F.obj ≫ j ≫ _ = (Ψ).toPresheafFiber V y F.obj ≫ u.presheafFiber.app F.obj ≫ j
  rw [← Category.assoc, invGerm, Category.assoc, descendedDeckStalk_unit_germ,
    arithmeticPointLift_move a s h fixed f ha p proj u moves,
    ← Category.assoc _ (u.presheafFiber.app F.obj) _, AffineEtaleStalk.pointMap_germ, invGerm]

include proj moves in
theorem descendedDeckStalk_natural {F G : Sheaf JY A} (v : F ⟶ G) :
    (pb ⋙ (Φ).sheafFiber).map v ≫ descendedDeckStalk a s h fixed f ha G =
      descendedDeckStalk a s h fixed f ha F ≫ (pb ⋙ (Φ).sheafFiber).map v := by
  let e := arithmeticPointStalkIso (A := A) s f p proj
  have nat : (Ψ).sheafFiber.map v ≫ e.inv.app G = e.inv.app F ≫ (pb ⋙ (Φ).sheafFiber).map v := e.inv.naturality v
  have comp (T : Sheaf JY A) : e.inv.app T ≫ descendedDeckStalk a s h fixed f ha T =
      u.sheafFiber.app T ≫ e.inv.app T := descendedDeckStalk_arithmetic a s h fixed f ha p proj u moves T
  apply (cancel_epi (e.inv.app F)).mp
  rw [← Category.assoc,← nat,Category.assoc,comp,← Category.assoc,u.sheafFiber.naturality,Category.assoc,nat,
    ← Category.assoc (e.inv.app F),comp,Category.assoc]

end DimensionGrowth.EtaleCompactSections
