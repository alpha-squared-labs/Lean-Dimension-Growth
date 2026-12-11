/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.GluedTwistAlgebra.Assemble
public import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Restrict
public import StacksFrontier.AlgebraicGeometry.Morphism.ChartPullback
public import StacksFrontier.AlgebraicGeometry.ProjTwistCompTwistMap.Comp
public import StacksFrontier.AlgebraicGeometry.TwistLocality.Basic
import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Pullback
public import StacksFrontier.AlgebraicGeometry.Morphism.Twist.ChartComparison

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.AlgebraicGeometry.ProjShared
open Stacks.AlgebraicGeometry.ProjTwistChain
open Stacks.AlgebraicGeometry.ProjTwistCompare
open Stacks.AlgebraicGeometry.RelativeProj
open Stacks.AlgebraicGeometry.RelativeProjBridge
open Stacks.AlgebraicGeometry.RelativeProjTwists
open Stacks.AlgebraicGeometry.RelativeProjMapDomain
open Stacks.AlgebraicGeometry.Tag07ZGMorphism

namespace Stacks.AlgebraicGeometry.Tag07ZGTwist


universe u

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra S}

variable (ψ : SheafGradedAlgebraHom A B)

/-! ### The congruence isomorphisms of the inverse image, composed -/

section CongrCalculus

attribute [local implicit_reducible] AlgebraicGeometry.Proj

variable {X Y : Scheme.{u}}

/-- The congruence isomorphism of the inverse image at a reflexive equality is the identity. By
proof irrelevance the equality has no other proof, so a rewrite with this equation still fires at
an occurrence whose proof term is some other expression of type `f = f`. -/
public theorem pullbackCongr_refl_eq {f : X ⟶ Y} :
    Scheme.Modules.pullbackCongr (rfl : f = f) = Iso.refl (Scheme.Modules.pullback f) :=
  eqToIso_refl _

/-- Undoing one congruence isomorphism and applying another is the congruence isomorphism between
their sources. The composite equation is an argument rather than the term `a.trans b.symm`, so
that the rewrite has no proof term to unify. -/
@[reassoc]
public theorem pullbackCongr_inv_comp_hom {f g k : X ⟶ Y} (a : f = k) (b : g = k) (c : f = g)
    (M : Y.Modules) :
    (Scheme.Modules.pullbackCongr a).inv.app M ≫ (Scheme.Modules.pullbackCongr c).hom.app M =
      (Scheme.Modules.pullbackCongr b).inv.app M := by
  subst a b
  simp [pullbackCongr_refl_eq]

/-- Applying one congruence isomorphism and undoing another is the congruence isomorphism between
their sources. -/
@[reassoc]
public theorem pullbackCongr_hom_comp_inv {f g k : X ⟶ Y} (a : f = k) (b : g = k) (c : f = g)
    (M : Y.Modules) :
    (Scheme.Modules.pullbackCongr a).hom.app M ≫ (Scheme.Modules.pullbackCongr b).inv.app M =
      (Scheme.Modules.pullbackCongr c).hom.app M := by
  subst a b
  simp [pullbackCongr_refl_eq]

/-- The same cancellation read from the other end. -/
@[reassoc]
public theorem pullbackCongr_inv_comp_hom' {f g k : X ⟶ Y} (a : f = k) (b : g = k) (c : f = g)
    (M : Y.Modules) :
    (Scheme.Modules.pullbackCongr c).inv.app M ≫ (Scheme.Modules.pullbackCongr a).hom.app M =
      (Scheme.Modules.pullbackCongr b).hom.app M := by
  subst a b
  simp [pullbackCongr_refl_eq]

end CongrCalculus

/-! ### Reassociations -/

section CatGeneral

variable {C : Type*} [Category C]

/-- `(a ≫ b ≫ c) ≫ g = a ≫ b ≫ c ≫ g`, at the level of variables. -/
public theorem comp₃_comp {X₀ X₁ X₂ X₃ X₄ : C} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃)
    (g : X₃ ⟶ X₄) : (a ≫ b ≫ c) ≫ g = a ≫ b ≫ c ≫ g := by
  simp only [Category.assoc]

/-- A functor applied to a three-fold composite, at the level of variables. This is
`CategoryTheory.Functor.map_comp` twice over, stated separately because at the concrete inverse
images below neither a rewrite nor a simp call can build the motive, the sheaves of modules in the
components not being spelled at the type the functor expects. -/
public theorem map_comp₃ {D : Type*} [Category D] (F : C ⥤ D) {X₀ X₁ X₂ X₃ : C} (f : X₀ ⟶ X₁)
    (g : X₁ ⟶ X₂) (k : X₂ ⟶ X₃) : F.map (f ≫ g ≫ k) = F.map f ≫ F.map g ≫ F.map k := by
  rw [F.map_comp, F.map_comp]

/-- Congruence in the third factor of a three-fold composite. -/
public theorem comp_comp_congr {X₀ X₁ X₂ X₃ : C} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) {f g : X₂ ⟶ X₃}
    (hfg : f = g) : a ≫ b ≫ f = a ≫ b ≫ g :=
  congrArg (fun z => a ≫ b ≫ z) hfg

end CatGeneral

/-! ### Pseudofunctoriality of the inverse image, in composable form -/

section Pseudo

variable {W X Y Z : Scheme.{u}}

/-- **The associativity coherence of the inverse image, read at a sheaf of modules.** This is
`AlgebraicGeometry.Scheme.Modules.pseudofunctor_associativity` with the whiskerings and the
associator evaluated at `M`, where the whiskerings become functor images and the associator
becomes an identity. -/
public theorem pseudofunctor_associativity_app (k : W ⟶ X) (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Z.Modules) :
    (Scheme.Modules.pullbackComp k (f ≫ g)).inv.app M ≫
        (Scheme.Modules.pullback k).map ((Scheme.Modules.pullbackComp f g).inv.app M) ≫
        (Scheme.Modules.pullbackComp k f).hom.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackComp (k ≫ f) g).hom.app M =
      (Scheme.Modules.pullbackCongr (Category.assoc k f g)).inv.app M :=
  congrArg (fun τ => τ.app M) (Scheme.Modules.pseudofunctor_associativity k f g)

/-- **Undoing the identification of the inverse image along a triple composite, one factor at a
time.** Undoing the identification along `k ≫ (f ≫ g)` and then, inside the inverse image along
`k`, the one along `f ≫ g`, is the same as undoing the identification along `(k ≫ f) ≫ g` and
then the one along `k ≫ f`, up to the congruence isomorphism of the reassociation. -/
@[reassoc]
public theorem pullbackComp_inv_app_comp_map (k : W ⟶ X) (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Z.Modules) :
    (Scheme.Modules.pullbackComp k (f ≫ g)).inv.app M ≫
        (Scheme.Modules.pullback k).map ((Scheme.Modules.pullbackComp f g).inv.app M) =
      (Scheme.Modules.pullbackCongr (Category.assoc k f g)).inv.app M ≫
        (Scheme.Modules.pullbackComp (k ≫ f) g).inv.app M ≫
        (Scheme.Modules.pullbackComp k f).inv.app ((Scheme.Modules.pullback g).obj M) := by
  rw [← pseudofunctor_associativity_app k f g M]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app, Functor.comp_obj,
    Category.comp_id]

/-- The same coherence read in the other direction: applying the identification along `f ≫ g`
inside the inverse image along `k` and then the one along `k ≫ (f ≫ g)` is, after undoing the
identification along `k ≫ f`, the identification along `(k ≫ f) ≫ g` followed by the congruence
isomorphism of the reassociation. -/
@[reassoc]
public theorem pullbackComp_hom_app_comp_map (k : W ⟶ X) (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Z.Modules) :
    (Scheme.Modules.pullbackComp k f).inv.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullback k).map ((Scheme.Modules.pullbackComp f g).hom.app M) ≫
        (Scheme.Modules.pullbackComp k (f ≫ g)).hom.app M =
      (Scheme.Modules.pullbackComp (k ≫ f) g).hom.app M ≫
        (Scheme.Modules.pullbackCongr (Category.assoc k f g)).hom.app M := by
  have h : ((Scheme.Modules.pullback k).mapIso ((Scheme.Modules.pullbackComp f g).app M) ≪≫
        (Scheme.Modules.pullbackComp k (f ≫ g)).app M).hom =
      ((Scheme.Modules.pullbackComp k f).app ((Scheme.Modules.pullback g).obj M) ≪≫
        (Scheme.Modules.pullbackComp (k ≫ f) g).app M ≪≫
        (Scheme.Modules.pullbackCongr (Category.assoc k f g)).app M).hom := by
    refine (Iso.inv_eq_inv _ _).mp ?_
    simpa only [Iso.trans_inv, Iso.app_inv, Functor.mapIso_inv, Category.assoc] using
      pullbackComp_inv_app_comp_map k f g M
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom] at h
  rw [h, Iso.inv_hom_id_app_assoc]

/-- **The left unitality coherence of the inverse image, read at a sheaf of modules.** This is
`AlgebraicGeometry.Scheme.Modules.pseudofunctor_left_unitality` with the whiskering and the left
unitor evaluated at `M`. -/
public theorem pseudofunctor_left_unitality_app (f : X ⟶ Y) (M : Y.Modules) :
    (Scheme.Modules.pullbackComp f (𝟙 Y)).inv.app M ≫
        (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackId Y).hom.app M) =
      (Scheme.Modules.pullbackCongr (Category.comp_id f)).hom.app M :=
  congrArg (fun τ => τ.app M) (Scheme.Modules.pseudofunctor_left_unitality f)

/-- **The identification of the inverse image along the identity, carried inside an inverse
image.** It is the identification of the inverse image along `f ≫ 𝟙` followed by the congruence
isomorphism of the unit law. -/
@[reassoc]
public theorem pullback_map_pullbackId_hom_app (f : X ⟶ Y) (M : Y.Modules) :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackId Y).hom.app M) =
      (Scheme.Modules.pullbackComp f (𝟙 Y)).hom.app M ≫
        (Scheme.Modules.pullbackCongr (Category.comp_id f)).hom.app M := by
  rw [← pseudofunctor_left_unitality_app f M, Iso.hom_inv_id_app_assoc]

/-- **Naturality of the pseudofunctoriality identification of the inverse image in the sheaf of
modules.** -/
@[reassoc]
public theorem pullbackComp_inv_app_comp_pullback_map (k : W ⟶ X) (f : X ⟶ Y) {M N : Y.Modules}
    (t : M ⟶ N) :
    (Scheme.Modules.pullbackComp k f).inv.app M ≫
        (Scheme.Modules.pullback k).map ((Scheme.Modules.pullback f).map t) =
      (Scheme.Modules.pullback (k ≫ f)).map t ≫
        (Scheme.Modules.pullbackComp k f).inv.app N :=
  ((Scheme.Modules.pullbackComp k f).inv.naturality t).symm

/-- **The five factors transporting a morphism between two inverse images to a pair of legs are
pseudo-natural in the leg.** A morphism `t` between the inverse images of `M` along `a` and of `N`
along `b` is transported to the inverse images along a pair of composites `q ≫ a` and `q ≫ b`,
named by two equations, by five factors; precomposing the presenting morphism `q` with a further
morphism `w` gives the inverse image along `w` of that transport, conjugated by the
pseudofunctoriality identifications for `w`.

The content is the associativity coherence of the inverse image, read at `M` and at `N`, and the
naturality of the pseudofunctoriality identification for `w` and `q`; the congruence isomorphisms
of the two legs contribute nothing, both of their equations becoming the reassociation. -/
public theorem pullback_five_comp_leg {W' V : Scheme.{u}} (w : W' ⟶ W) (q : W ⟶ V)
    (a : V ⟶ X) (b : V ⟶ Y) {M : X.Modules} {N : Y.Modules}
    (t : (Scheme.Modules.pullback a).obj M ⟶ (Scheme.Modules.pullback b).obj N)
    {d : W ⟶ X} (hd : q ≫ a = d) {i : W ⟶ Y} (hi : q ≫ b = i)
    {d' : W' ⟶ X} (hd' : (w ≫ q) ≫ a = d') (hwd : w ≫ d = d')
    {i' : W' ⟶ Y} (hi' : (w ≫ q) ≫ b = i') (hwi : w ≫ i = i') :
    (Scheme.Modules.pullbackCongr hd').inv.app M ≫
        (Scheme.Modules.pullbackComp (w ≫ q) a).inv.app M ≫
        (Scheme.Modules.pullback (w ≫ q)).map t ≫
        (Scheme.Modules.pullbackComp (w ≫ q) b).hom.app N ≫
        (Scheme.Modules.pullbackCongr hi').hom.app N =
      (Scheme.Modules.pullbackCongr hwd).inv.app M ≫
        (Scheme.Modules.pullbackComp w d).inv.app M ≫
        (Scheme.Modules.pullback w).map
          ((Scheme.Modules.pullbackCongr hd).inv.app M ≫
            (Scheme.Modules.pullbackComp q a).inv.app M ≫
            (Scheme.Modules.pullback q).map t ≫
            (Scheme.Modules.pullbackComp q b).hom.app N ≫
            (Scheme.Modules.pullbackCongr hi).hom.app N) ≫
        (Scheme.Modules.pullbackComp w i).hom.app N ≫
        (Scheme.Modules.pullbackCongr hwi).hom.app N := by
  subst hd
  subst hi
  subst hwd
  subst hwi
  obtain rfl : hd' = Category.assoc w q a := Subsingleton.elim _ _
  obtain rfl : hi' = Category.assoc w q b := Subsingleton.elim _ _
  simp only [pullbackCongr_refl_eq, Iso.refl_inv, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc]
  rw [pullbackComp_inv_app_comp_map_assoc, pullbackComp_inv_app_comp_pullback_map_assoc,
    pullbackComp_hom_app_comp_map]

/-- **The three factors transporting a morphism out of an inverse image to a given leg are
pseudo-natural in the leg.** The companion of
`Stacks.AlgebraicGeometry.Tag07ZGTwist.pullback_five_comp_leg` for a morphism whose target is a
sheaf of modules on the scheme the leg maps to, rather than an inverse image along a second
morphism; the second leg is then the presenting morphism itself and only three factors are
needed. -/
@[reassoc]
public theorem pullback_three_comp_leg {W' V : Scheme.{u}} (w : W' ⟶ W) (q : W ⟶ V)
    (a : V ⟶ X) {M : X.Modules} {N : V.Modules}
    (t : (Scheme.Modules.pullback a).obj M ⟶ N)
    {c : W ⟶ X} (hc : q ≫ a = c)
    {c' : W' ⟶ X} (hc' : (w ≫ q) ≫ a = c') (hwc : w ≫ c = c') :
    (Scheme.Modules.pullbackCongr hc').inv.app M ≫
        (Scheme.Modules.pullbackComp (w ≫ q) a).inv.app M ≫
        (Scheme.Modules.pullback (w ≫ q)).map t =
      (Scheme.Modules.pullbackCongr hwc).inv.app M ≫
        (Scheme.Modules.pullbackComp w c).inv.app M ≫
        (Scheme.Modules.pullback w).map
          ((Scheme.Modules.pullbackCongr hc).inv.app M ≫
            (Scheme.Modules.pullbackComp q a).inv.app M ≫
            (Scheme.Modules.pullback q).map t) ≫
        (Scheme.Modules.pullbackComp w q).hom.app N := by
  subst hc
  subst hwc
  obtain rfl : hc' = Category.assoc w q a := Subsingleton.elim _ _
  simp only [pullbackCongr_refl_eq, Iso.refl_inv, NatTrans.id_app, Category.id_comp,
    Functor.map_comp, Category.assoc]
  rw [pullbackComp_inv_app_comp_map_assoc, pullbackComp_inv_app_comp_pullback_map_assoc,
    Iso.inv_hom_id_app, Category.comp_id]

end Pseudo

end Stacks.AlgebraicGeometry.Tag07ZGTwist

end
