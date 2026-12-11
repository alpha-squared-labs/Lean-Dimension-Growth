/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactSectionVanishing
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import TauCeti.CategoryTheory.Sites.ExtensionByZero.FullyFaithful
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-! Extension by zero for an open immersion on the small étale site.
It is the sheafified left Kan extension along postcomposition, and
it is left adjoint to restriction of sheaves. -/

@[expose] public noncomputable section

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

set_option backward.isDefEq.respectTransparency false

namespace DimensionGrowth.EtaleCompactSections

variable {X S : Scheme.{u}} (j : X ⟶ S) [IsOpenImmersion j]

local instance : MorphismProperty.IsStableUnderComposition @Etale :=
  MorphismProperty.IsMultiplicative.toIsStableUnderComposition

/-- Viewing an étale `X`-scheme as an étale `S`-scheme. -/
abbrev openSite : X.Etale ⥤ S.Etale := MorphismProperty.Over.map ⊤ (inferInstance : Etale j)

instance : (openSite j).Faithful where
  map_injective h := by
    apply (Scheme.Etale.forget X ⋙ Over.forget X).map_injective
    exact (Scheme.Etale.forget S ⋙ Over.forget S).congr_map h

instance : (openSite j).Full where
  map_surjective {V W} φ :=
    ⟨MorphismProperty.Over.homMk (φ.left : V.left ⟶ W.left)
      ((cancel_mono j).mp ((Category.assoc _ _ _).trans (MorphismProperty.Over.w φ))),by apply (Scheme.Etale.forget S ⋙ Over.forget S).map_injective; rfl⟩

private def land {W : X.Etale} {V : S.Etale} (g : V ⟶ (openSite j).obj W) :
    Σ Z : X.Etale, (openSite j).obj Z ≅ V := by
  have : Etale (g.left : V.left ⟶ W.left) := inferInstanceAs (Etale g.left)
  have : Etale W.hom := W.prop
  exact ⟨Scheme.Etale.mk ((g.left : V.left ⟶ W.left) ≫ W.hom), MorphismProperty.Over.isoMk (Iso.refl V.left)
    ((Category.id_comp _).trans ((Category.assoc _ _ _).trans (MorphismProperty.Over.w g)).symm)⟩

instance : (openSite j).IsContinuous X.smallEtaleTopology S.smallEtaleTopology := by
  apply Functor.isContinuous_of_coverPreserving (compatiblePreservingOfDownwardsClosed _ _ (fun f ↦ land j f))
  constructor
  intro W D hD
  apply (covering_iff _).mpr
  intro w
  obtain ⟨V,g,v,hg,hw⟩ := (covering_iff D).mp hD w
  exact ⟨_,(openSite j).map g,v,Sieve.image_mem_functorPushforward _ _ hg,hw⟩

instance : (openSite j).IsCocontinuous X.smallEtaleTopology S.smallEtaleTopology where
  cover_lift {W} D hD := by
    apply (covering_iff _).mpr
    intro w
    obtain ⟨V,g,v,hg,hw⟩ := (covering_iff D).mp hD w
    have : Etale (g.left : V.left ⟶ W.left) := inferInstanceAs (Etale g.left)
    have : Etale W.hom := W.prop
    let Z : X.Etale := Scheme.Etale.mk ((g.left : V.left ⟶ W.left) ≫ W.hom)
    let d : Z ⟶ W := MorphismProperty.Over.homMk g.left rfl
    let e := (land j g).2
    have eq : (openSite j).map d = e.hom ≫ g := by
      apply (Scheme.Etale.forget S ⋙ Over.forget S).map_injective
      exact (Category.id_comp _).symm
    exact ⟨Z,d,v,show D ((openSite j).map d) from eq ▸ D.downward_closed hg e.hom, hw⟩

variable {R : Type u} [Ring R]

instance (F : X.Etaleᵒᵖ ⥤ ModuleCat.{u} R) : (openSite j).op.HasPointwiseLeftKanExtension F :=
  Functor.hasPointwiseLeftKanExtension_op_of_fullyFaithful (.ofFullyFaithful _)
    (fun _ _ f ↦ ⟨(land j f).1,⟨(land j f).2⟩⟩) F

/-- Extension by zero on the small étale site, computed as the sheafified
left Kan extension. -/
abbrev extensionByZero (R : Type u) [Ring R] :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} R) ⥤ Sheaf S.smallEtaleTopology (ModuleCat.{u} R) :=
  Functor.sheafPullbackConstruction.sheafPullback (openSite j) _ _ _

/-- The usual `j_! ⊣ j^*` adjunction for restriction along an open immersion. -/
def extensionByZeroAdjunction : extensionByZero j R ⊣ (openSite j).sheafPushforwardContinuous
    (ModuleCat.{u} R) X.smallEtaleTopology S.smallEtaleTopology :=
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (openSite j) _ _ _

/-- At every geometric point off the open, the actual stalk of `j_! F` is zero. -/
theorem extensionByZero_boundary (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R))
    (x : S) (hx : x ∉ Set.range j) :
    IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj ((extensionByZero j R).obj F)) := by
  let adj := (extensionByZeroAdjunction (R := R) j).comp
    (Scheme.pointSmallEtale (geometricPoint x)).skyscraperSheafAdjunction
  rw [IsZero.iff_id_eq_zero]
  apply (adj.homEquiv F _).injective
  ext W : 3
  apply Pi.hom_ext
  intro t
  let v := Scheme.pointSmallEtaleFiberObjToPreimage (geometricPoint x) (geometricPoint_image x)
    (X := (openSite j).obj W.unop) t
  exact (hx ⟨W.unop.hom v.1,v.2⟩).elim

/-- The restriction of `j_! F` recovers `F`. The Kan-extension unit is
an isomorphism on the open; the sheafification map is locally bijective. -/
def restrictionIso (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    F ≅ ((openSite j).sheafPushforwardContinuous (ModuleCat.{u} R) _ _).obj
      ((extensionByZero j R).obj F) := by
  let G := openSite j
  let H := G.op.lan.obj F.obj
  let α := toSheafify S.smallEtaleTopology H
  let η : F ⟶ ((openSite j).sheafPushforwardContinuous (ModuleCat.{u} R) _ _).obj
      ((extensionByZero j R).obj F) := ⟨(G.op.lanUnit.app F.obj) ≫ Functor.whiskerLeft G.op α⟩
  have hi := Presheaf.isLocallyInjective_whisker X.smallEtaleTopology S.smallEtaleTopology G α
  have hs := Presheaf.isLocallySurjective_whisker X.smallEtaleTopology S.smallEtaleTopology G α
  have he : IsIso η := (Sheaf.isLocallyBijective_iff_isIso η).mp (by
    change Presheaf.IsLocallyInjective X.smallEtaleTopology ((G.op.lanUnit.app F.obj) ≫ Functor.whiskerLeft G.op α) ∧
      Presheaf.IsLocallySurjective X.smallEtaleTopology ((G.op.lanUnit.app F.obj) ≫ Functor.whiskerLeft G.op α)
    constructor <;> infer_instance)
  exact asIso η

end DimensionGrowth.EtaleCompactSections
