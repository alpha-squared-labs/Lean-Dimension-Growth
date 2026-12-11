/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Whiskering

/-! Composition of the restriction squares for coefficient functions and
compact cohomology, and passage to their adjoint extension square. -/
@[expose] public section
open CategoryTheory
namespace DimensionGrowth.Deligne
namespace CoefficientSquare
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A A' X X' B B' : Type*} [Category* A] [Category* A'] [Category* X] [Category* X']
  [Category* B] [Category* B']
  {l : A' ⥤ A} {m : X' ⥤ X} {r : B' ⥤ B}
  {p : A ⥤ X} {p' : A' ⥤ X'} {h : X ⥤ B} {h' : X' ⥤ B'}
  (s : p' ⋙ m ≅ l ⋙ p) (t : h' ⋙ r ≅ m ⋙ h)

def composeRestriction : (p' ⋙ h') ⋙ r ≅ l ⋙ p ⋙ h :=
  Functor.isoWhiskerLeft p' t ≪≫ Functor.isoWhiskerRight s h

theorem composeRestriction_map (a : p ⟶ p) (a' : p' ⟶ p')
    (w : Functor.whiskerRight a' m ≫ s.hom = s.hom ≫ Functor.whiskerLeft l a) :
    Functor.whiskerRight (Functor.whiskerRight a' h') r ≫ (composeRestriction s t).hom =
      (composeRestriction s t).hom ≫ Functor.whiskerLeft l (Functor.whiskerRight a h) := by
  apply NatTrans.ext
  funext Z
  have sq : m.map (a'.app Z) ≫ s.hom.app Z = s.hom.app Z ≫ a.app (l.obj Z) := NatTrans.congr_app w Z
  have inner : r.map (h'.map (a'.app Z)) ≫ t.hom.app _ = t.hom.app _ ≫ h.map (m.map (a'.app Z)) := t.hom.naturality _
  change r.map (h'.map (a'.app Z)) ≫ t.hom.app _ ≫ h.map (s.hom.app Z) =
    (t.hom.app _ ≫ h.map (s.hom.app Z)) ≫ h.map (a.app (l.obj Z))
  rw [← Category.assoc,inner,Category.assoc,← h.map_comp,sq,h.map_comp,Category.assoc]

variable {v : A ⥤ B} {v' : A' ⥤ B'} {L : A ⥤ A'} {E : B ⥤ B'}
    (ladj : L ⊣ l) (eadj : E ⊣ r) (c : v' ⋙ r ≅ l ⋙ v)

def coefficientUnit : v ⟶ L ⋙ v' ⋙ r :=
  Functor.whiskerRight ladj.unit v ≫ Functor.whiskerLeft L c.inv

def extension : v ⋙ E ⟶ L ⋙ v' where
  app M := (eadj.homEquiv _ _).symm ((coefficientUnit ladj c).app M)
  naturality M N u := eadj.homEquiv_naturality_right_square (v.map u)
    ((coefficientUnit ladj c).app N) ((coefficientUnit ladj c).app M) (v'.map (L.map u))
    ((coefficientUnit ladj c).naturality u)

theorem extension_unit (M : A) :
    eadj.homEquiv _ _ ((extension ladj eadj c).app M) ≫ c.hom.app (L.obj M) = v.map (ladj.unit.app M) := by
  change eadj.homEquiv _ _ ((eadj.homEquiv _ _).symm _) ≫ _ = _
  rw [Equiv.apply_symm_apply]
  change (v.map (ladj.unit.app M) ≫ c.inv.app _) ≫ c.hom.app _ = _
  rw [Category.assoc,c.inv_hom_id_app]
  exact Category.comp_id _

theorem extension_map (a : v ⟶ v) (a' : v' ⟶ v')
    (w : Functor.whiskerRight a' r ≫ c.hom = c.hom ≫ Functor.whiskerLeft l a) :
    Functor.whiskerRight a E ≫ extension ladj eadj c = extension ladj eadj c ≫ Functor.whiskerLeft L a' := by
  apply NatTrans.ext
  funext M
  refine eadj.homEquiv_naturality_right_square (a.app M) ((coefficientUnit ladj c).app M)
    ((coefficientUnit ladj c).app M) (a'.app (L.obj M)) ?_
  let N := L.obj M
  let e := c.app N
  have sq : r.map (a'.app N) ≫ e.hom = e.hom ≫ a.app (l.obj N) := NatTrans.congr_app w N
  have invSq : a.app (l.obj N) ≫ e.inv = e.inv ≫ r.map (a'.app N) := by
    apply (cancel_epi e.hom).mp
    rw [← Category.assoc,← sq,Category.assoc,e.hom_inv_id]
    exact (Category.comp_id _).trans (e.hom_inv_id_assoc _).symm
  change a.app M ≫ v.map (ladj.unit.app M) ≫ e.inv = (v.map (ladj.unit.app M) ≫ e.inv) ≫ _
  rw [← Category.assoc,← a.naturality,Category.assoc]
  exact (congrArg (v.map (ladj.unit.app M) ≫ ·) invSq).trans (Category.assoc _ _ _).symm

variable {J : Type*} [Category* J] {D : J ⥤ A} {D' : J ⥤ A'}
    (u : v ⋙ E ≅ L ⋙ v') (d : D ⋙ L ≅ D')

def diagramExtension : (D ⋙ v) ⋙ E ≅ D' ⋙ v' :=
  Functor.isoWhiskerLeft D u ≪≫ Functor.isoWhiskerRight d v'

theorem diagramExtension_map (a : v ⟶ v) (a' : v' ⟶ v')
    (w : Functor.whiskerRight a E ≫ u.hom = u.hom ≫ Functor.whiskerLeft L a') :
    Functor.whiskerRight (Functor.whiskerLeft D a) E ≫ (diagramExtension u d).hom =
      (diagramExtension u d).hom ≫ Functor.whiskerLeft D' a' := by
  apply NatTrans.ext
  funext j
  let Z := D.obj j
  have sq : E.map (a.app Z) ≫ u.hom.app Z = u.hom.app Z ≫ a'.app (L.obj Z) := NatTrans.congr_app w Z
  change E.map (a.app Z) ≫ u.hom.app Z ≫ v'.map (d.hom.app j) =
    (u.hom.app Z ≫ v'.map (d.hom.app j)) ≫ a'.app (D'.obj j)
  rw [← Category.assoc,sq,Category.assoc,Category.assoc]
  exact congrArg (u.hom.app Z ≫ ·) (a'.naturality (d.hom.app j)).symm

end CoefficientSquare
end DimensionGrowth.Deligne
