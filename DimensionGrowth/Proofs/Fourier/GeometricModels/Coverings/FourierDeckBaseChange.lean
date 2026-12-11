/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.BaseChangeHorizontalPaste

/-! Equivariance of the canonical derived base change arrow in the
compactified Artin–Schreier chart. -/

public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ] {X S U V : Scheme.{0}}
local notation "pb" f:arg => etaleModuleDerivedInverseImageGeneral.{0,0} Λ f
local notation "pf" f:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f
local notation "compI" f:arg g:arg => etaleModuleDerivedInverseImageCompIsoUnconditional.{0,0} Λ f g

/-- Descent of a derived pullback along an endomorphism over the base. -/
@[expose] def deckPullbackAt (b : X ⟶ S) (d : X ⟶ X) (hd : d ≫ b = b)
    (E : DerivedCategory (EtaleModules.{0,0} Λ S)) :
    (pb d).obj ((pb b).obj E) ≅ (pb b).obj E :=
  ((compI d b).app E).symm ≪≫ eqToIso (congrArg (fun f => (pb f).obj E) hd)

variable (j : U ⟶ S) (b : X ⟶ S) (v : V ⟶ U) (i : V ⟶ X) (w : v ≫ j = i ≫ b)
    (d : X ⟶ X) (a : V ⟶ V) (wa : a ≫ i = i ≫ d) (hd : d ≫ b = b) (ha : a ≫ v = v)
local notation "bc" => etaleModuleDerivedBaseChangeGeneral.{0,0} Λ j b v i w
local notation "act" => etaleModuleDerivedBaseChangeGeneral.{0,0} Λ i d a i wa

private theorem transportArrow {B V C D : Type*} [Category* C] [Category* D]
    (I : C ⥤ D) (P : B → D) (R : V → C) (W : B → V → Prop)
    (m : ∀ b v, W b v → (P b ⟶ I.obj (R v)))
    {b' b : B} {v' v : V} (w' : W b' v') (w : W b v) (eb : b' = b) (ev : v' = v) :
    m b' v' w' ≫ I.map (eqToHom (congrArg R ev)) = eqToHom (congrArg P eb) ≫ m b v w := by
  subst b' v'
  rw [eqToHom_refl,I.map_id]
  exact (Category.comp_id (m b v w)).trans (Category.id_comp (m b v w)).symm

private theorem cancelPasted {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A B J M : D} {E T N : C} (p : A ≅ B) (s : B ⟶ J) (a : J ⟶ F.obj E)
    (t : E ⟶ T) (e : T ⟶ N) (v : A ⟶ M) (b : M ⟶ F.obj N) (m : A ⟶ F.obj T)
    (h : m = p.hom ≫ s ≫ a ≫ F.map t) (hm : m ≫ F.map e = v ≫ b) :
    s ≫ a ≫ F.map (t ≫ e) = (p.inv ≫ v) ≫ b := by
  apply (cancel_epi p.hom).mp
  simpa only [h,Functor.map_comp,Category.assoc,Iso.hom_inv_id_assoc] using hm

private theorem withoutIdentities {C : Type*} [Category* C] {A B D E H : C}
    (m : A ⟶ H) (x : A ⟶ B) (y : B ⟶ D) (z : D ⟶ E) (t : E ⟶ H)
    (h : m = x ≫ 𝟙 _ ≫ y ≫ 𝟙 _ ≫ z ≫ 𝟙 _ ≫ t) : m = x ≫ y ≫ z ≫ t := by
  simpa only [Category.id_comp] using h

set_option maxHeartbeats 800000 in
private theorem pastedAt (outer : (a ≫ v) ≫ j = i ≫ d ≫ b)
    (K : DerivedCategory (EtaleModules.{0,0} Λ U)) :
    (etaleModuleDerivedBaseChangeGeneral.{0,0} Λ j (d ≫ b) (a ≫ v) i outer).app K =
      (compI d b).hom.app ((pf j).obj K) ≫ (pb d).map ((bc).app K) ≫
      (act).app ((pb v).obj K) ≫ (pf i).map ((compI a v).inv.app K) :=
  withoutIdentities _ _ _ _ _
    (NatTrans.congr_app (etaleModuleDerivedBaseChange_hComp.{0,0} Λ d b a v i i j wa w outer) K)

/-- Horizontal pasting identifies the canonical base change action upstairs
with descent on the pullback of Rj_*K. -/
theorem derivedBaseChange_deck (K : DerivedCategory (EtaleModules.{0,0} Λ U)) :
    (pb d).map ((bc).app K) ≫ (act).app ((pb v).obj K) ≫ (pf i).map (deckPullbackAt Λ v a ha K).hom =
      (deckPullbackAt Λ b d hd ((pf j).obj K)).hom ≫ (bc).app K := by
  have outer : (a ≫ v) ≫ j = i ≫ d ≫ b := by rw [ha,hd,w]
  have paste := pastedAt Λ j b v i w d a wa outer K
  let P (f : X ⟶ S) := (pb f).obj ((pf j).obj K)
  let R (g : V ⟶ U) := (pb g).obj K
  let m (f : X ⟶ S) (g : V ⟶ U) (h : g ≫ j = i ≫ f) : P f ⟶ (pf i).obj (R g) :=
    (etaleModuleDerivedBaseChangeGeneral.{0,0} Λ j f g i h).app K
  have move := transportArrow (pf i) P R (fun f g => g ≫ j = i ≫ f) m outer w hd ha
  exact cancelPasted (pf i) ((compI d b).app ((pf j).obj K))
    ((pb d).map ((bc).app K)) ((act).app ((pb v).obj K)) ((compI a v).inv.app K)
    (eqToHom (congrArg R ha)) (eqToHom (congrArg P hd)) ((bc).app K) (m _ _ outer) paste move

/-- On a Cartesian square where ordinary base change is invertible, the
upstairs deck action is conjugate to the descent action on the pullback.
The second comparison is pulled back along the deck map. -/
theorem derivedBaseChange_deck_conjugate (K : DerivedCategory (EtaleModules.{0,0} Λ U))
    (invertible : IsIso ((bc).app K)) :
    (act).app ((pb v).obj K) ≫ (pf i).map (deckPullbackAt Λ v a ha K).hom =
      ((pb d).mapIso (asIso ((bc).app K))).inv ≫ (deckPullbackAt Λ b d hd ((pf j).obj K)).hom ≫ (bc).app K := by
  exact (Iso.eq_inv_comp ((pb d).mapIso (asIso ((bc).app K)))).2
    (derivedBaseChange_deck Λ j b v i w d a wa hd ha K)


end DimensionGrowth.Fourier
