/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactBoundaryPullback
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtalePunctureCohomology

/-! A closed geometric point of the small étale site. A pointed étale
neighbourhood can be shrunk to distinguish the specified lift from all
other lifts of the same geometric point. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace DimensionGrowth.EtaleCompactSections

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (p : Spec (.of Ω) ⟶ X)
local notation "Φ" => Scheme.pointSmallEtale p

/-- Shrink an étale neighbourhood by a Zariski open so that all the lifts
of the closed geometric point induce the given lift in the original
neighbourhood. Closedness here includes equality of the residue fields. -/
theorem closedPoint_isolateLift [IsClosedImmersion p] (W : X.Etale)
    (x : (Φ).fiber.obj W) :
    ∃ (V : X.Etale) (i : V ⟶ W) (y : (Φ).fiber.obj V),
      (Φ).fiber.map i y = x ∧ ∀ z : (Φ).fiber.obj V, (Φ).fiber.map i z = x := by
  let a := pullback.fst W.hom p
  let b := pullback.snd W.hom p
  let v : Spec (.of Ω) ⟶ pullback W.hom p := pullback.lift x.left (𝟙 _) ((Over.w x).trans (Category.id_comp _).symm)
  have va : v ≫ a = x.left := pullback.lift_fst ..
  have vb : v ≫ b = 𝟙 _ := pullback.lift_snd ..
  have : Mono v := ⟨fun f g w ↦ by simpa only [Category.assoc,vb,Category.comp_id] using congrArg (· ≫ b) w⟩
  have : Etale (v ≫ b) := vb ▸ inferInstance
  have : Etale v := Etale.of_comp v b
  have : IsOpenImmersion v := IsOpenImmersion.of_flat_of_mono _
  obtain ⟨t,ht,eq⟩ := a.isClosedEmbedding.isInducing.isOpen_iff.mp v.isOpenMap.isOpen_range
  let T : W.left.Opens := ⟨t,ht⟩
  have mem : x.left (default : Spec (.of Ω)) ∈ Set.range T.ι := by
    refine ⟨⟨_,?_⟩,rfl⟩
    have h := eq.symm.subset (Set.mem_range_self (f := v) default)
    change a (v default) ∈ t at h
    rwa [← Scheme.Hom.comp_apply,va] at h
  let u := liftPointToOpen T.ι x.left mem
  have hu : u ≫ T.ι = x.left := liftPointToOpen_fac T.ι x.left mem
  let V := Scheme.Etale.mk (T.ι ≫ W.hom)
  let i : V ⟶ W := MorphismProperty.Over.homMk T.ι
  let y : (Φ).fiber.obj V := Over.homMk u (by change u ≫ T.ι ≫ W.hom = p; rw [← Category.assoc, hu]; exact Over.w x)
  refine ⟨V,i,y,Over.OverMorphism.ext hu,?_⟩
  intro z
  let c := (Φ).fiber.map i z
  let l : Spec (.of Ω) ⟶ pullback W.hom p := pullback.lift c.left (𝟙 _) ((Over.w c).trans (Category.id_comp _).symm)
  have la : l ≫ a = c.left := pullback.lift_fst ..
  have lb : l ≫ b = 𝟙 _ := pullback.lift_snd ..
  have hl : l default ∈ Set.range v := by
    apply eq.subset
    change a (l default) ∈ t
    rw [← Scheme.Hom.comp_apply,la]
    exact (z.left (default : Spec (.of Ω))).property
  let h := liftPointToOpen v l hl
  have eh : h ≫ v = l := liftPointToOpen_fac v l hl
  have idh : h = 𝟙 _ := by simpa only [← eh,Category.assoc,vb,Category.comp_id] using lb
  have lv : l = v := by rw [← eh,idh,Category.id_comp]
  exact Over.OverMorphism.ext (la.symm.trans (lv ▸ va))

variable {A : Type 1} [Category.{0} A] [HasProducts.{0} A] [HasColimitsOfSize.{0,0} A]

private def diagonalSky (M : A) (W : X.Etale) :
    M ⟶ ((Φ).skyscraperPresheaf M).obj (op W) :=
  Pi.lift fun _ ↦ 𝟙 _

private theorem diag_germ (M : A) (W : X.Etale) (x : (Φ).fiber.obj W) :
    diagonalSky p M W ≫ (Φ).toPresheafFiber W x ((Φ).skyscraperPresheaf M) =
      diagonalSky p M (baseObject X) ≫ (Φ).toPresheafFiber (baseObject X)
        (Over.homMk p (Category.comp_id _)) ((Φ).skyscraperPresheaf M) := by
  let t := toBase W
  have h : (Φ).fiber.map t x = Over.homMk p (Category.comp_id _) := Over.OverMorphism.ext (Over.w x)
  rw [← h, ← (Φ).toPresheafFiber_w t x, ← Category.assoc]
  congr 1
  apply Pi.hom_ext
  intro z
  simp [diagonalSky]

private theorem counit_germ (M : A) (W : X.Etale) (x : (Φ).fiber.obj W) :
    (Φ).toPresheafFiber W x ((Φ).skyscraperPresheaf M) ≫
      (Φ).skyscraperSheafAdjunction.counit.app M = Pi.π _ x := by
  have eq := (Φ).skyscraperSheafAdjunction.homEquiv_symm_id M
  let e := (Φ).skyscraperSheafAdjunction_homEquiv_symm_apply (𝟙 ((Φ).skyscraperSheaf M))
  rw [← eq]
  erw [e, (Φ).toPresheafFiber_skyscraperPresheafHomEquiv_symm]
  exact Category.id_comp _

/-- The stalk-to-skyscraper adjunction counit evaluates the unique local
coordinate at a closed geometric point with separably closed residue field. -/
theorem closedPoint_skyscraper_counit_isIso [IsClosedImmersion p] (M : A) :
    IsIso ((Φ).skyscraperSheafAdjunction.counit.app M) := by
  let b : (Φ).fiber.obj (baseObject X) := Over.homMk p (Category.comp_id _)
  let inv := diagonalSky p M (baseObject X) ≫
    (Φ).toPresheafFiber (baseObject X) b ((Φ).skyscraperPresheaf M)
  refine ⟨⟨inv,?_,?_⟩⟩
  · apply (Φ).presheafFiber_hom_ext
    intro W x
    change (Φ).toPresheafFiber W x ((Φ).skyscraperPresheaf M) ≫ (Φ).skyscraperSheafAdjunction.counit.app M ≫ inv = _ ≫ 𝟙 _
    rw [← Category.assoc]
    erw [counit_germ p M W x, Category.comp_id]
    obtain ⟨V,i,y,hy,iso⟩ := closedPoint_isolateLift p W x
    have d : inv = diagonalSky p M V ≫ (Φ).toPresheafFiber V y ((Φ).skyscraperPresheaf M) :=
      (diag_germ p M V y).symm
    rw [d,← hy,← (Φ).toPresheafFiber_w i y,← Category.assoc]
    congr 1
    apply Pi.hom_ext
    intro z
    simp only [Category.assoc,diagonalSky,Pi.lift_comp_π,iso]
    change Pi.π _ x ≫ 𝟙 M = Pi.map' (f := fun _ : (Φ).fiber.obj W ↦ M) (g := fun _ : (Φ).fiber.obj V ↦ M) ((Φ).fiber.map i) (fun _ ↦ 𝟙 M) ≫ Pi.π _ z
    rw [Pi.map'_comp_π,iso]
  · change (diagonalSky p M (baseObject X) ≫ _) ≫ _ = 𝟙 M
    rw [Category.assoc,counit_germ]
    simp [diagonalSky]

/-- At a geometric point away from a closed puncture its skyscraper has zero stalk. -/
theorem closedPoint_skyscraper_off [HasZeroMorphisms A] [IsClosedImmersion p] (M : A)
    {E : Type} [Field E] [IsSepClosed E] (s : Spec (.of E) ⟶ X)
    (outside : s default ∉ Set.range p) :
    IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj ((Φ).skyscraperSheaf M)) := by
  let Ψ := Scheme.pointSmallEtale s
  let T : X.Opens := ⟨(Set.range p)ᶜ,p.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let G := (Φ).skyscraperPresheaf M
  rw [IsZero.iff_id_eq_zero]
  apply Ψ.presheafFiber_hom_ext
  intro W x
  let a := pullback.fst W.hom T.ι
  let b := pullback.snd W.hom T.ι
  let V := Scheme.Etale.mk (a ≫ W.hom)
  let i : V ⟶ W := MorphismProperty.Over.homMk a
  have mem : s default ∈ Set.range T.ι := ⟨⟨_,outside⟩,rfl⟩
  let u := liftPointToOpen T.ι s mem
  have hu : u ≫ T.ι = s := liftPointToOpen_fac T.ι s mem
  let l := pullback.lift x.left u ((Over.w x).trans hu.symm)
  have la : l ≫ a = x.left := pullback.lift_fst ..
  let y : Ψ.fiber.obj V := Over.homMk l (by change l ≫ a ≫ W.hom = s; rw [← Category.assoc, la]; exact Over.w x)
  have hy : Ψ.fiber.map i y = x := Over.OverMorphism.ext la
  have no (z : (Φ).fiber.obj V) : False := by
    have h : z.left ≫ b ≫ T.ι = p := by rw [← pullback.condition]; exact Over.w z
    have heq : T.ι (b (z.left (default : Spec (.of Ω)))) = p default := by
      exact (Scheme.Hom.comp_apply b T.ι _).symm.trans ((Scheme.Hom.comp_apply z.left (b ≫ T.ι) _).symm.trans (congrArg (fun f : Spec (.of Ω) ⟶ X ↦ f default) h))
    exact (b (z.left (default : Spec (.of Ω)))).property ⟨_,heq.symm⟩
  have z : IsZero (G.obj (op V)) := by
    rw [IsZero.iff_id_eq_zero]
    exact Pi.hom_ext _ _ (fun z ↦ (no z).elim)
  change Ψ.toPresheafFiber W x G ≫ 𝟙 _ = Ψ.toPresheafFiber W x G ≫ 0
  rw [← hy,← Ψ.toPresheafFiber_w i y G, z.eq_of_tgt (G.map i.op) 0, zero_comp,zero_comp,zero_comp]

end DimensionGrowth.EtaleCompactSections
