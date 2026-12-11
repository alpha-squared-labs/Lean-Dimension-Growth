/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteCoverTransfer
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleOpenLocalization
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed

/-! A universally closed morphism sends a sheaf with zero geometric stalks
on a fibre to a direct image with zero stalk at that base point. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{0}} {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "pt" x:arg => Scheme.pointSmallEtale (geometricPoint x)

/-- The Zariski open of the test scheme where a section is étale-locally zero. -/
def sectionVanishingOpen (F : Sheaf S.smallEtaleTopology M) (W : S.Etale) (z : F.obj.obj (op W)) : W.left.Opens where
  carrier := {x | ∃ (V : S.Etale) (a : V ⟶ W), x ∈ Set.range a.left ∧ F.obj.map a.op z = 0}
  is_open' := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨V,a,hx,hz⟩
    have : Etale (a.left : V.left ⟶ W.left) := inferInstanceAs (Etale a.left)
    exact ⟨Set.range a.left,fun _ h ↦ ⟨V,a,h,hz⟩,a.left.isOpenMap.isOpen_range,hx⟩

theorem mem_sectionVanishingOpen_of_stalk_zero (F : Sheaf S.smallEtaleTopology M) (W : S.Etale)
    (z : F.obj.obj (op W)) (y : W.left) (zero : IsZero ((pt (W.hom y)).sheafFiber.obj F)) :
    y ∈ sectionVanishingOpen F W z := by
  let x := W.hom y
  let Φ := pt x
  obtain ⟨v,hv⟩ := Scheme.pointSmallEtaleFiberObjToPreimage_surjective (geometricPoint x)
    (geometricPoint_image _) W ⟨y,rfl⟩
  have : Subsingleton ↑((Φ.presheafFiber (A := M)).obj F.obj) := (ModuleCat.isZero_iff_subsingleton.mp zero)
  obtain ⟨N,a,b,h,hz⟩ := (Φ.toPresheafFiber_eq_iff' W v z 0).mp (Subsingleton.elim _ _)
  let ξ : Spec (.of (SeparableClosure (S.residueField x))) := default
  exact ⟨N,a,⟨b.left ξ,(congrArg (fun t : Φ.fiber.obj W ↦ t.left ξ) h).trans (congrArg Subtype.val hv)⟩,
    by simpa only [map_zero] using hz⟩

/-- Sections restrict to zero on any étale object mapping into their vanishing open. -/
theorem section_map_zero_of_range_subset (F : Sheaf S.smallEtaleTopology M) {W N : S.Etale}
    (a : N ⟶ W) (z : F.obj.obj (op W)) (van : ∀ y : N.left, a.left y ∈ sectionVanishingOpen F W z) :
    F.obj.map a.op z = 0 := by
  let G := underlyingAbelian F
  apply etaleSection_ext_geometric G
  intro x t
  let Φ := pt x
  let v := Φ.fiber.map a t
  let ξ : Spec (.of (SeparableClosure (S.residueField x))) := default
  obtain ⟨V,g,⟨w,hw⟩,hz⟩ := van (t.left ξ)
  have : Etale (g.left : V.left ⟶ W.left) := inferInstanceAs (Etale g.left)
  obtain ⟨l,hl,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed g.left v.left w hw
  let b : Φ.fiber.obj V := Over.homMk l (by
    change l ≫ V.hom = geometricPoint x
    rw [← MorphismProperty.Over.w g,← Category.assoc,hl]
    exact Over.w v)
  have hb : Φ.fiber.map g b = v := Over.OverMorphism.ext hl
  change Φ.toPresheafFiber N t G.obj (G.obj.map a.op z) = Φ.toPresheafFiber N t G.obj 0
  rw [Φ.toPresheafFiber_w_apply,map_zero]
  change Φ.toPresheafFiber W v G.obj z = 0
  rw [← hb,← Φ.toPresheafFiber_w_apply]
  exact (congrArg (Φ.toPresheafFiber _ b G.obj) hz).trans (map_zero _)

variable {Y X : Scheme.{0}} (f : Y ⟶ X) [UniversallyClosed f]
local notation "pf" => (etaleBaseChange f).sheafPushforwardContinuous M X.smallEtaleTopology Y.smallEtaleTopology

/-- The image of the closed support of a test section is closed. If all
geometric stalks above a point vanish, every direct-image germ there vanishes. -/
theorem properDirectImage_zeroStalk (F : Sheaf Y.smallEtaleTopology M) (x : X)
    (van : ∀ y : Y, f y = x → IsZero ((pt y).sheafFiber.obj F)) :
    IsZero ((pt x).sheafFiber.obj ((pf).obj F)) := by
  let Φ := pt x
  let G := (pf).obj F
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply subsingleton_of_forall_eq 0
  intro c
  obtain ⟨W,t,z,rfl⟩ := Φ.toPresheafFiber_jointly_surjective (P := G.obj) c
  let Q := (etaleBaseChange f).obj W
  let π := pullback.fst W.hom f
  let ξ : Spec (.of (SeparableClosure (X.residueField x))) := default
  let H := sectionVanishingOpen F Q z
  let O : W.left.Opens := ⟨(π '' (H : Set Q.left)ᶜ)ᶜ,(π.isClosedMap _ H.isOpen.isClosed_compl).isOpen_compl⟩
  have ht : t.left ξ ∈ O := by
    rintro ⟨y,hy,eq⟩
    apply hy (mem_sectionVanishingOpen_of_stalk_zero F Q z y (van _ ?_))
    calc f (Q.hom y) = W.hom (π y) := congrArg (fun h : Q.left ⟶ X ↦ h y) pullback.condition.symm
         _ = W.hom (t.left ξ) := congrArg W.hom eq
         _ = x := (congrArg (fun h ↦ h ξ) (show t.left ≫ W.hom = geometricPoint x from Over.w t)).trans (geometricPoint_image x)
  let i : O.toScheme ⟶ W.left := O.ι
  let N := Scheme.Etale.mk (i ≫ W.hom)
  let a : N ⟶ W := MorphismProperty.Over.homMk i rfl
  have mem : t.left ξ ∈ Set.range i := ⟨⟨t.left ξ,ht⟩,rfl⟩
  let l := liftPointToOpen i t.left mem
  have hl := liftPointToOpen_fac i t.left mem
  let b : Φ.fiber.obj N := Over.homMk l (by
    change l ≫ i ≫ W.hom = geometricPoint x
    rw [← Category.assoc,hl]
    exact Over.w t)
  have hb : Φ.fiber.map a b = t := Over.OverMorphism.ext hl
  have h : G.obj.map a.op z = 0 := by
    apply section_map_zero_of_range_subset F ((etaleBaseChange f).map a) z
    intro y
    by_contra off
    let g := ((etaleBaseChange f).map a).left
    have eq : g ≫ π = pullback.fst N.hom f ≫ i := pullback.lift_fst ..
    have inside : i (pullback.fst N.hom f y) ∈ O := (pullback.fst N.hom f y).property
    exact inside ⟨g y,off,congrArg (fun h ↦ h y) eq⟩
  rw [← hb,← Φ.toPresheafFiber_w_apply,h,map_zero]

end DimensionGrowth.EtaleCompactSections
