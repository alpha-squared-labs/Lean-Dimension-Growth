/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDerivedSectionsEvaluation
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleStalkFibreThroughBase
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ClosedSubschemeSections
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChange
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDerivedBaseChangePasting
import all DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperBaseChangeFibre
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherStalkRectangle

/-! Evaluate a strict local higher direct image at a geometric lift. Its germ
on ordinary sections is inverse image on the separably closed field. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleBaseChange
open EtaleCompactSections EtaleCompactSections.HenselianPoint DerivedComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {R Ω : Type} [CommRing R] [Field Ω] [IsSepClosed Ω]
  {A : CommRingCat.{0}} [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
  {X W : Scheme.{0}} (f : X ⟶ Spec A) (η : Spec (CommRingCat.of Ω) ⟶ Spec A)
  (a : W ⟶ X) (b : W ⟶ Spec (CommRingCat.of Ω)) (w : a ≫ f = b ≫ η)
local notation "M" => ModuleCat.{0} R
local notation "K" => Spec (CommRingCat.of Ω)
local notation "s" => localClosedPoint A
local notation "P₀" => Scheme.pointSmallEtale (s)
local notation "P₁" => Scheme.pointSmallEtale (𝟙 K)
local notation "Pη" => Scheme.pointSmallEtale η
local notation "Γ" Y:arg => (sheafSections (Scheme.smallEtaleTopology Y) M).obj (op (baseObject Y))
local notation "pb" u:arg => arithmeticPullback u M
local notation "pIso" => arithmeticPointStalkIso («A» := M) (𝟙 K) η η (Category.id_comp η)

/-- The germ of a global section at a chosen geometric point of the strict local base. -/
def traitSectionsGerm :
    (Γ (Spec A)) ⟶ (Pη).sheafFiber (A := M) where
  app G := (Pη).toPresheafFiber (baseObject (Spec A)) (Over.homMk η (Category.comp_id _)) G.obj
  naturality _ _ g := ((Pη).toPresheafFiber_naturality g.hom _ _).symm

/-- The germ of a strict local section, expressed on the inverse-image sheaf
over the chosen separably closed field. -/
def traitPointGerm : (P₀).sheafFiber (A := M) ⟶ (pb η) ⋙ (P₁).sheafFiber :=
  (strictLocalSections A).hom ≫ traitSectionsGerm η ≫ (pIso).inv

local instance fibreAdditive {Z : Scheme.{0}} (P : GrothendieckTopology.Point.{0} Z.smallEtaleTopology) :
    (P.sheafFiber (A := M)).Additive := P.sheafFiber.additive_of_preserves_binary_products
attribute [local instance] EtaleNearbyCycles.pullback_finiteLimits

/-- Agreement of the two ordinary section maps on the square implies agreement
with the map through the stalk of the higher direct image in every degree. -/
theorem traitHigherRestriction_of_sections
    (β : (Γ X) ⋙ 𝟭 M ⟶ (pb a) ⋙ (Γ W))
    (h : ∀ G, (pointPushSections f (P₀) (strictLocalSections A)).hom.app G ≫ β.app G =
      (traitPointGerm η).app ((push f R).obj G) ≫ (P₁).sheafFiber.map ((comparison f η a b w).app G) ≫
        (pointPushSections b (P₁) geometricPointSections).hom.app ((pb a).obj G))
    (F : Sheaf X.smallEtaleTopology M) (q : ℕ) :
    (deriveSquare (U := pb a) (V := 𝟭 M) β q).app F =
      (strictLocalHigherPush A f F q).inv ≫ (strictLocalSections A).hom.app (((push f R).rightDerived q).obj F) ≫
        (traitSectionsGerm η).app (((push f R).rightDerived q).obj F) ≫
          higherOnStalk f η a b w (𝟙 K) η (Category.id_comp η) F q ≫
            (pointHigherPush b ((pb a).obj F) q).hom := by
  let c₀ := pointPushSections f (P₀) (strictLocalSections (R := R) A)
  let c₁ := pointPushSections b (P₁) (geometricPointSections (R := R))
  have eq := deriveSquare_evaluation (comparison f η a b w) (traitPointGerm η) c₀ c₁ β h F q
  have h₀ : (exactPostcomp (push f R) (P₀).sheafFiber (Γ X) c₀ q).hom.app F =
      (strictLocalHigherPush A f F q).hom := by rfl
  have h₁ : (exactPostcomp (push b R) (P₁).sheafFiber (Γ W) c₁ q).hom.app ((pb a).obj F) =
      (pointHigherPush b ((pb a).obj F) q).hom := by rfl
  have hc : (deriveSquare (comparison (R := R) f η a b w) q).app F = higher f η a b w F q := by rfl
  rw [h₀, h₁, hc] at eq
  apply (cancel_epi (strictLocalHigherPush A f F q).hom).mp
  rw [Iso.hom_inv_id_assoc]
  simpa only [traitPointGerm, higherOnStalk, NatTrans.comp_app, Category.assoc] using eq


section Ordinary

/-- Base change of the terminal étale object is canonically terminal. -/
def terminalEtalePullback {Y Z : Scheme.{0}} (v : Z ⟶ Y) :
    (etaleBaseChange v).obj (baseObject Y) ≅ baseObject Z :=
  MorphismProperty.Over.isoMk (asIso (pullback.snd (𝟙 Y) v)) (Category.comp_id _)

/-- Pull a section over the terminal étale object back along a scheme morphism. -/
def ordinarySectionsPullback {Y Z : Scheme.{0}} (v : Z ⟶ Y) :
    (Γ Y) ⟶ (pb v) ⋙ (Γ Z) :=
  Stacks.Sites.sectionsPullbackComparison (etaleBaseChange v) M _ _ (smallEtaleModuleAdjunction v R)
    (terminalEtalePullback v).inv

/-- On the base, taking the germ at the chosen lift agrees with ordinary
pullback of sections on the separably closed field. -/
theorem traitPointGerm_sections (G : Sheaf (Spec A).smallEtaleTopology M) :
    (traitPointGerm η).app G ≫ (geometricPointSections (Ω := Ω)).hom.app ((pb η).obj G) =
      (strictLocalSections A).hom.app G ≫ (ordinarySectionsPullback η).app G := by
  let B := baseObject (Spec A)
  let B' := baseObject K
  let x : (Pη).fiber.obj B := Over.homMk η (Category.comp_id η)
  let y : (P₁).fiber.obj B' := Over.homMk (𝟙 K) (Category.comp_id _)
  let v := arithmeticPointLift (𝟙 K) η η (Category.id_comp η) B x
  let l := (terminalEtalePullback η).inv
  let H := (pb η).obj G
  have hv : v = (P₁).fiber.map l y := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (pullback.snd (𝟙 (Spec A)) η)).mp
    exact (Over.w v).trans (Over.w ((P₁).fiber.map l y)).symm
  have un : (Pη).toPresheafFiber B x G.obj ≫ (pIso).inv.app G =
      ((smallEtaleModuleAdjunction η R).unit.app G).hom.app (op B) ≫
        (P₁).toPresheafFiber ((etaleBaseChange η).obj B) v H.obj :=
    (P₁).toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app _ (arithmeticPointFiberIso (𝟙 K) η η (Category.id_comp η)) M G B x
  have eg : (geometricPointSections (Ω := Ω) (R := R)).inv.app H = (P₁).toPresheafFiber B' y H.obj := by
    simp [geometricPointSections, B', y]
    rfl
  rw [hv, ← (P₁).toPresheafFiber_w l y] at un
  let e := (geometricPointSections (Ω := Ω) (R := R)).app H
  change (((strictLocalSections A).hom.app G ≫ ((Pη).toPresheafFiber B x G.obj ≫ (pIso).inv.app G)) ≫ e.hom) =
    (strictLocalSections A).hom.app G ≫ ((smallEtaleModuleAdjunction η R).unit.app G).hom.app (op B) ≫ H.obj.map l.op
  rw [un, ← eg]
  change ((_ ≫ _ ≫ _ ≫ e.inv) ≫ e.hom) = _
  simp only [Category.assoc, e.inv_hom_id, Category.comp_id]

end Ordinary

end DimensionGrowth.EtaleBaseChange
