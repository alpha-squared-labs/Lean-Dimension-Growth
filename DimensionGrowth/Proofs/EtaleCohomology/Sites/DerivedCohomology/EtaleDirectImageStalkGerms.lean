/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDeckStalkTransport
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldGeometricCohomology
/-! The map from a direct-image stalk to a stalk upstairs, constructed on étale
neighbourhoods. Its equivariance is expressed in terms of the action on lifts. -/

universe v

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections DimensionGrowth.AffineEtaleStalk
namespace DimensionGrowth.EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
section Sites
variable {C D : Type*} [Category.{0} C] [Category.{0} D]
  {J : GrothendieckTopology C} {L : GrothendieckTopology D}
  (a : C ⥤ D) (P : J.Point.{0}) (Q : L.Point.{0}) (e : a ⋙ Q.fiber ≅ P.fiber)
  {R : Type} [CommRing R] (H : Dᵒᵖ ⥤ ModuleCat.{v} R)

def sectionGerm : P.presheafFiber.obj (a.op ⋙ H) ⟶ Q.presheafFiber.obj H := by
  refine P.presheafFiberDesc (P := a.op ⋙ H) (fun V z ↦ Q.toPresheafFiber (a.obj V) (e.inv.app V z) H) ?_
  intro V W h z
  change H.map (a.map h).op ≫ _ = _
  rw [Q.toPresheafFiber_w]
  have eq : Q.fiber.map (a.map h) (e.inv.app V z) = e.inv.app W (P.fiber.map h z) :=
    (e.inv.naturality_apply h z).symm
  exact congrArg (fun v ↦ Q.toPresheafFiber (a.obj W) v H) eq

theorem sectionGerm_section (V : C) (z : P.fiber.obj V) :
    P.toPresheafFiber V z (a.op ⋙ H) ≫ sectionGerm a P Q e H = Q.toPresheafFiber _ (e.inv.app V z) H :=
  P.toPresheafFiber_presheafFiberDesc _ _ V z
end Sites

variable {X Y : Scheme.{0}} (f : X ⟶ Y) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y) (hy : x ≫ f = y)
  {R : Type} [CommRing R] (F : Sheaf X.smallEtaleTopology (ModuleCat.{v} R))
local notation "P" => Scheme.pointSmallEtale y
local notation "Q" => Scheme.pointSmallEtale x
local notation "E" => arithmeticPointFiberIso x f y hy
local notation "G" => ((etaleBaseChange f).sheafPushforwardContinuous _ Y.smallEtaleTopology X.smallEtaleTopology).obj F

def directImageGerm : (P).sheafFiber.obj (G) ⟶ (Q).sheafFiber.obj F :=
  sectionGerm (etaleBaseChange f) (P) (Q) (E) F.obj

theorem directImageGerm_section (V : Y.Etale) (z : (P).fiber.obj V) :
    (P).toPresheafFiber V z (G).obj ≫ directImageGerm f x y hy F =
      (Q).toPresheafFiber _ ((E).inv.app V z) F.obj :=
  sectionGerm_section (etaleBaseChange f) (P) (Q) (E) F.obj V z

theorem directImageGerm_equivariant (u : (P) ⟶ (P)) (v : (Q) ⟶ (Q))
    (move : ∀ (V : Y.Etale) (z : (P).fiber.obj V),
      (E).inv.app V (u.hom.app V z) = v.hom.app _ ((E).inv.app V z)) :
    u.sheafFiber.app (G) ≫ directImageGerm f x y hy F =
      directImageGerm f x y hy F ≫ v.sheafFiber.app F := by
  apply (P).presheafFiber_hom_ext
  intro V z
  change (P).toPresheafFiber V z (G).obj ≫ u.presheafFiber.app (G).obj ≫ _ =
    (P).toPresheafFiber V z (G).obj ≫ directImageGerm f x y hy F ≫ v.presheafFiber.app F.obj
  rw [← Category.assoc,pointMap_germ,directImageGerm_section,← Category.assoc,directImageGerm_section]
  exact (congrArg (fun t ↦ (Q).toPresheafFiber _ t F.obj) (move V z)).trans (pointMap_germ v F.obj _ _).symm
end DimensionGrowth.EtaleBaseChange
