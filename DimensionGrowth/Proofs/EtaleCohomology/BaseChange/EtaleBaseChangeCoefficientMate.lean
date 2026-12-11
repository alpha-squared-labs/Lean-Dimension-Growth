/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.SmallEtaleSheafBaseChange
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.SmallEtaleSheafBaseChange
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.DirectImageSystem

/-! Compatibility of the ordinary étale base-change map with change of
coefficients, via the adjunctions defining the inverse images. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {A B : Type*} [Category* A] [Category* B] (D : A ⥤ B)
  [∀ (Z : Scheme.{0}), Z.smallEtaleTopology.HasSheafCompose D]
  [∀ {X Y : Scheme.{0}} (p : X ⟶ Y), (smallEtalePushforward p A).IsRightAdjoint]
  [∀ {X Y : Scheme.{0}} (p : X ⟶ Y), (smallEtalePushforward p B).IsRightAdjoint]
local notation "U" Z:arg => sheafCompose (Scheme.smallEtaleTopology Z) D

/-- Coefficient change on inverse images, transposed from its strict
commutation with direct images. -/
def coefficientPullbackMate {X Y : Scheme.{0}} (p : X ⟶ Y) :
    (U Y) ⋙ smallEtaleSheafPullback B p ⟶ smallEtaleSheafPullback A p ⋙ (U X) :=
  (mateEquiv (smallEtaleSheafAdjunction A p) (smallEtaleSheafAdjunction B p)).symm
    (𝟙 _ : smallEtalePushforward p A ⋙ (U Y) ⟶ (U X) ⋙ smallEtalePushforward p B)

variable {S T X W : Scheme.{0}} (f : X ⟶ S) (g : T ⟶ S) (a : W ⟶ X) (b : W ⟶ T) (w : a ≫ f = b ≫ g)

omit [∀ {X Y : Scheme.{0}} (p : X ⟶ Y), (smallEtalePushforward p A).IsRightAdjoint] in
/-- On sections the direct image identification is restriction along the
canonical isomorphism of iterated étale pullbacks. -/
theorem squarePush_sections (H : Sheaf W.smallEtaleTopology A) (V : S.Etale) :
    ((smallEtaleSheafSquarePushforwardComp A g f b a w.symm).hom.app H).hom.app (op V) =
      H.obj.map (((smallEtaleBaseChangeComp' b g (b ≫ g) rfl).inv.app V ≫
        (smallEtaleBaseChangeComp' a f (b ≫ g) w.symm).hom.app V).op) := by
  let d := smallEtalePushforwardComp' a f (b ≫ g) w.symm A
  let e := smallEtalePushforwardComp' b g (b ≫ g) rfl A
  have hd := push_comp'_hom_app_hom_app a f (b ≫ g) w.symm A H (op V)
  have he : (e.inv.app H).hom.app (op V) = H.obj.map ((smallEtaleBaseChangeComp' b g (b ≫ g) rfl).inv.app V).op :=
    (Iso.inv_eq_inv (((sheafSections S.smallEtaleTopology A).obj (op V)).mapIso (e.app H))
      (H.obj.mapIso ((smallEtaleBaseChangeComp' b g (b ≫ g) rfl).app V).op)).mpr
      (push_comp'_hom_app_hom_app b g (b ≫ g) rfl A H (op V))
  change (d.hom.app H).hom.app (op V) ≫ (e.inv.app H).hom.app (op V) = _
  rw [he, hd, op_comp, Functor.map_comp]
  rfl


/-- Changing coefficients commutes with the ordinary small étale base-change map. -/
theorem coefficientPullbackMate_baseChange :
    TwoSquare.hComp (smallEtaleSheafBaseChange A g f b a w.symm) (coefficientPullbackMate D g) =
      TwoSquare.hComp (coefficientPullbackMate D a) (smallEtaleSheafBaseChange B g f b a w.symm) := by
  apply (mateEquiv (smallEtaleSheafAdjunction A a) (smallEtaleSheafAdjunction B g)).injective
  refine (mateEquiv_vcomp (smallEtaleSheafAdjunction A a) (smallEtaleSheafAdjunction A g)
    (smallEtaleSheafAdjunction B g) (smallEtaleSheafBaseChange A g f b a w.symm)
    (coefficientPullbackMate D g)).trans (Eq.trans ?_ (mateEquiv_vcomp
      (smallEtaleSheafAdjunction A a) (smallEtaleSheafAdjunction B a)
      (smallEtaleSheafAdjunction B g) (coefficientPullbackMate D a)
      (smallEtaleSheafBaseChange B g f b a w.symm)).symm)
  simp only [smallEtaleSheafBaseChange, coefficientPullbackMate, Equiv.apply_symm_apply]
  refine NatTrans.ext (funext fun H ↦ ?_)
  apply (sheafToPresheaf _ _).map_injective
  refine NatTrans.ext (funext fun V ↦ ?_)
  simp only [TwoSquare.vComp_app, NatTrans.id_app]
  change D.map (((smallEtaleSheafSquarePushforwardComp A g f b a w.symm).hom.app H).hom.app V) ≫ 𝟙 _ =
    𝟙 _ ≫ ((smallEtaleSheafSquarePushforwardComp B g f b a w.symm).hom.app ((U W).obj H)).hom.app V
  simp only [Category.comp_id, Category.id_comp]
  rw [squarePush_sections f g a b w H V.unop, squarePush_sections f g a b w ((U W).obj H) V.unop]
  rfl

/-- Direct image and objectwise change of coefficients commute on sections. -/
abbrev coefficientPush {X Y : Scheme.{0}} (p : X ⟶ Y) :
    smallEtalePushforward p A ⋙ (U Y) ⟶ (U X) ⋙ smallEtalePushforward p B := 𝟙 _

/-- The same compatibility expressed as two vertically pasted squares. This
form can be passed directly to the right-derived comparison. -/
theorem coefficientBaseChange_paste :
    (TwoSquare.vComp (smallEtaleSheafBaseChange A g f b a w.symm) (coefficientPush D b)).whiskerRight
        (coefficientPullbackMate D g) =
      (TwoSquare.vComp (coefficientPush D f) (smallEtaleSheafBaseChange B g f b a w.symm)).whiskerLeft
        (coefficientPullbackMate D a) := by
  refine NatTrans.ext (funext fun F ↦ ?_)
  have h := NatTrans.congr_app (coefficientPullbackMate_baseChange D f g a b w) F
  simpa [TwoSquare.hComp_app, TwoSquare.vComp_app, TwoSquare.whiskerLeft_app,
    TwoSquare.whiskerRight_app, coefficientPush] using h

end DimensionGrowth.EtaleBaseChange
