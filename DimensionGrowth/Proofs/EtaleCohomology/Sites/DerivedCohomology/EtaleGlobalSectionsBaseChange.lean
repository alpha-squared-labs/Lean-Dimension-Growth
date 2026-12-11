/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleBaseChangeCoefficientMate
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitSectionsEvaluation
import all DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitSpecialization
import all DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitSectionsEvaluation
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleStalkFibreThroughBase
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChange
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.SmallEtaleSheafBaseChange
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.DirectImageSystem

/-! On the strict local base, the original germ-to-fibre comparison is the
right-derived pullback of global sections on the scheme-theoretic fibre. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleBaseChange
open EtaleCompactSections Stacks.EtaleCohomology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {R : Type} [CommRing R] {T S X W : Scheme.{0}}
  (f : X ⟶ S) (g : T ⟶ S) (a : W ⟶ X) (b : W ⟶ T) (w : a ≫ f = b ≫ g)
local notation "M" => ModuleCat.{0} R
local notation "Γ" Y:arg => (sheafSections (Scheme.smallEtaleTopology Y) M).obj (op (baseObject Y))
local notation "pb" u:arg => arithmeticPullback u M
local notation "site" u:arg => etaleBaseChange u
local notation "l" u:arg => (terminalEtalePullback u).inv
local notation "adj" u:arg => smallEtaleModuleAdjunction u R

attribute [local instance] adjointPush

set_option maxHeartbeats 850000 in
/-- Pulling back global sections commutes with the ordinary étale base-change
map of a commutative square, after identification of the terminal objects. -/
theorem ordinarySectionsPullback_square (F : Sheaf X.smallEtaleTopology M) :
    F.obj.map (l f).op ≫ (ordinarySectionsPullback a).app F =
      (ordinarySectionsPullback g).app ((push f R).obj F) ≫
        (Γ T).map ((comparison f g a b w).app F) ≫
          ((pb a).obj F).obj.map (l b).op := by
  let G := (push f R).obj F
  let H := (pb a).obj F
  let n := (comparison f g a b w).app F
  let u := (adj a).unit.app F
  let v := (adj g).unit.app G
  let B := baseObject S
  let k := (smallEtaleBaseChangeComp' b g (b ≫ g) rfl).inv.app B ≫
    (smallEtaleBaseChangeComp' a f (b ≫ g) w.symm).hom.app B
  have mate : v ≫ (push g R).map n =
      (push f R).map u ≫ (smallEtaleSheafSquarePushforwardComp M g f b a w.symm).hom.app H := by
    let e := (smallEtaleSheafAdjunction M g).homEquiv G ((push b R).obj H)
    have z := smallEtaleSheafBaseChange_app_eq M g f b a w.symm F
    have p : n = (smallEtaleSheafBaseChange M g f b a w.symm).app F :=
      congrArg (fun t ↦ t.app F) (comparison_eq_smallEtale (R := R) f g a b w)
    have eq : e n = (push f R).map u ≫ (smallEtaleSheafSquarePushforwardComp M g f b a w.symm).hom.app H :=
      e.eq_symm_apply.mp (p.trans z)
    exact (Adjunction.homEquiv_unit (smallEtaleSheafAdjunction M g) ..).symm.trans eq
  have atB := congrArg (fun m ↦ m.hom.app (op B)) mate
  change v.hom.app (op B) ≫ n.hom.app (op ((site g).obj B)) =
    u.hom.app (op ((site f).obj B)) ≫ _ at atB
  rw [squarePush_sections f g a b w H B] at atB
  have path : (l a) ≫ (site a).map (l f) = ((l b) ≫ (site b).map (l g)) ≫ k := by
    let t : IsTerminal (baseObject W) := IsTerminal.ofUniqueHom (fun U ↦ toBase U) (fun _ m ↦ eq_toBase m)
    let i := (terminalEtalePullback a).symm ≪≫ (site a).mapIso (terminalEtalePullback f).symm
    exact (t.ofIso i).hom_ext _ _
  have hl := u.hom.naturality (l f).op
  have hr := n.hom.naturality (l g).op
  change F.obj.map (l f).op ≫ u.hom.app _ = u.hom.app _ ≫ H.obj.map ((site a).map (l f)).op at hl
  change ((pb g).obj G).obj.map (l g).op ≫ n.hom.app _ = n.hom.app _ ≫ H.obj.map ((site b).map (l g)).op at hr
  change F.obj.map (l f).op ≫ u.hom.app _ ≫ H.obj.map (l a).op =
    (v.hom.app _ ≫ ((pb g).obj G).obj.map (l g).op) ≫ n.hom.app _ ≫ H.obj.map (l b).op
  rw [← Category.assoc, hl, Category.assoc, Category.assoc (v.hom.app _), ← Category.assoc (((pb g).obj G).obj.map _), hr]
  change u.hom.app _ ≫ H.obj.map ((site a).map (l f)).op ≫ H.obj.map (l a).op =
    v.hom.app _ ≫ (n.hom.app _ ≫ H.obj.map ((site b).map (l g)).op) ≫ H.obj.map (l b).op
  rw [Category.assoc (n.hom.app _), ← Category.assoc (v.hom.app _)]
  have ht : v.hom.app (op B) ≫ n.hom.app (op ((site g).obj B)) = u.hom.app (op ((site f).obj B)) ≫ H.obj.map k.op := atB
  erw [ht]
  rw [Category.assoc]
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, ← op_comp]
  rw [path]


section Restriction

open EtaleCompactSections.HenselianPoint DerivedComparison
variable {Ω : Type} [Field Ω] [IsSepClosed Ω]
  {A : CommRingCat.{0}} [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
  (fT : X ⟶ Spec A) (η : Spec (CommRingCat.of Ω) ⟶ Spec A)
  (bK : W ⟶ Spec (CommRingCat.of Ω)) (comm : a ≫ fT = bK ≫ η)
local notation "K" => Spec (CommRingCat.of Ω)
local notation "s" => localClosedPoint A
local notation "P₀" => Scheme.pointSmallEtale (s)
local notation "P₁" => Scheme.pointSmallEtale (𝟙 K)
attribute [local instance] EtaleNearbyCycles.pullback_finiteLimits

/-- The right-derived square of ordinary pullback of sections. -/
def derivedSectionsPullback (F : Sheaf X.smallEtaleTopology M) (q : ℕ) :
    ((Γ X).rightDerived q).obj F ⟶ ((Γ W).rightDerived q).obj ((pb a).obj F) :=
  (deriveSquare (V := 𝟭 M) (U := pb a) ((Γ X).rightUnitor.hom ≫ ordinarySectionsPullback a) q).app F

private theorem pointPushSections_app {Y Z : Scheme.{0}} (p : Z ⟶ Y) (P : GrothendieckTopology.Point.{0} Y.smallEtaleTopology)
    (e : P.sheafFiber (A := M) ≅ (Γ Y)) (F : Sheaf Z.smallEtaleTopology M) :
    (pointPushSections p P e).hom.app F = e.hom.app ((push p R).obj F) ≫ F.obj.map (l p).op := rfl

/-- On a strict local base, the map obtained by taking the geometric germ
and evaluating the higher base change equals derived pullback of global sections. -/
theorem traitHigherRestriction_eq_pullback (F : Sheaf X.smallEtaleTopology M) (q : ℕ) :
    derivedSectionsPullback a F q =
      (strictLocalHigherPush A fT F q).inv ≫ (strictLocalSections A).hom.app (((push fT R).rightDerived q).obj F) ≫
        (traitSectionsGerm η).app (((push fT R).rightDerived q).obj F) ≫
          higherOnStalk fT η a bK comm (𝟙 K) η (Category.id_comp η) F q ≫
            (pointHigherPush bK ((pb a).obj F) q).hom := by
  apply traitHigherRestriction_of_sections fT η a bK comm
  intro G
  let H := (pb a).obj G
  let c := (comparison fT η a bK comm).app G
  let γ := (traitPointGerm η).app ((push fT R).obj G)
  let e := geometricPointSections (R := R) (Ω := Ω)
  let t := (strictLocalSections A).hom.app ((push fT R).obj G)
  have germ := traitPointGerm_sections η ((push fT R).obj G)
  have natural := e.hom.naturality c
  have square := ordinarySectionsPullback_square fT η a bK comm G
  rw [pointPushSections_app, pointPushSections_app]
  have unitβ : ((Γ X).rightUnitor.hom ≫ ordinarySectionsPullback (R := R) a).app G =
      (ordinarySectionsPullback a).app G := Category.id_comp _
  rw [unitβ]
  simp only [Category.assoc]
  erw [square]
  change t ≫ (ordinarySectionsPullback η).app _ ≫ (Γ K).map c ≫ H.obj.map (l bK).op =
    γ ≫ (P₁).sheafFiber.map c ≫ e.hom.app ((push bK R).obj H) ≫ H.obj.map (l bK).op
  rw [← Category.assoc, ← germ, Category.assoc]
  exact congrArg (γ ≫ ·) ((reassoc_of% natural.symm) (H.obj.map (l bK).op))

end Restriction

section Original

open EtaleCompactSections.HenselianPoint
variable {Ω : Type} [Field Ω] [IsSepClosed Ω]
  {A : CommRingCat.{0}} [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
  (j : Spec A ⟶ S) (η : Spec (CommRingCat.of Ω) ⟶ Spec A)
local notation "K" => Spec (CommRingCat.of Ω)
local notation "Pt" => Scheme.pointSmallEtale (𝟙 K)
local notation "Wη" => pullback f (η ≫ j)
local notation "bη" => pullback.snd f (η ≫ j)
local notation "pT" => pullback.snd f j
local notation "vT" => pullback.fst f j
local notation "iη" => fibreToBaseChanged f j η

/-- The arrow from the total space on the strict local base to the original
geometric fibre is derived pullback of ordinary sections, with coefficient transport. -/
theorem traitCohomologyToOriginalFibre_eq_pullback (F : Sheaf X.smallEtaleTopology M) (q : ℕ) :
    traitCohomologyToOriginalFibre f j η F q =
      derivedSectionsPullback (iη) ((pb (vT)).obj F) q ≫
        ((Γ (Wη)).rightDerived q).map ((fibreCoefficientComp f j η).hom.app F) := by
  let G := (pb (vT)).obj F
  let c := (fibreCoefficientComp f j η).hom.app F
  have n := (higherPushSectionsNat (R := R) (bη) (Pt) geometricPointSections q).hom.naturality c
  have h := traitHigherRestriction_eq_pullback (iη) (pT) η (bη) (fibreToBaseChanged_snd f j η) G q
  rw [h]
  simp only [traitCohomologyToOriginalFibre, traitGermToOriginalFibre, Category.assoc]
  exact congrArg (fun m ↦ (strictLocalHigherPush A (pT) G q).inv ≫
      (strictLocalSections A).hom.app _ ≫ (traitSectionsGerm η).app _ ≫
        higherOnStalk (pT) η (iη) (bη) (fibreToBaseChanged_snd f j η) (𝟙 K) η (Category.id_comp η) G q ≫ m) n

end Original

end DimensionGrowth.EtaleBaseChange

namespace DimensionGrowth.EtaleBaseChange
open EtaleCompactSections EtaleCompactSections.HenselianPoint EtaleSpecialization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {R Ω : Type} [CommRing R] [Field Ω] [IsSepClosed Ω]
  {A : CommRingCat.{0}} [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
  {Y S : Scheme.{0}} (π : Y ⟶ S) (j : Spec A ⟶ S) (s : Spec (CommRingCat.of Ω) ⟶ Spec A)
local notation "M" => ModuleCat.{0} R
local notation "Sh" T:arg => Sheaf (Scheme.smallEtaleTopology T) M
local notation "Γ" T:arg => (sheafSections (Scheme.smallEtaleTopology T) M).obj (op (baseObject T))
local notation "pb" g:arg => arithmeticPullback g M
local notation "P" g:arg => Scheme.pointSmallEtale g

/-- On a named geometric fibre, a lift of the closed point acts on cohomology
by restricting the same total-space class, after identifying coefficients. -/
theorem specializedStalkToFibre_restriction (r : Spec (CommRingCat.of Ω) ⟶ S) (wr : s ≫ j = r)
    (b : pullback π r ⟶ pullback π j)
    (b₁ : b ≫ pullback.fst π j = pullback.fst π r)
    (b₂ : b ≫ pullback.snd π j = pullback.snd π r ≫ s)
    (pt : (P r) ⟶ (P (localClosedPoint A ≫ j)))
    (hpt : ∀ (U : S.Etale) (x : (P (localClosedPoint A ≫ j)).fiber.obj U),
      ((pt.hom.app U) x).left = s ≫ lift j U x)
    (F : Sh Y) (q : ℕ) :
    let c := eqToIso (congrArg (fun z ↦ pb z) b₁.symm) ≪≫ arithmeticPullbackComp M b (pullback.fst π j)
    (pt.sheafFiber.app (((push π R).rightDerived q).obj F) ≫ stalkToFibre π F r q) ≫
        ((Γ (pullback π r)).rightDerived q).map (c.hom.app F) =
      closedHigherStalkToTraitCohomology j π F q ≫ derivedSectionsPullback b ((pb (pullback.fst π j)).obj F) q := by
  subst r
  have eqb : b = fibreToBaseChanged π j s := pullback.hom_ext (b₁.trans (fibreToBaseChanged_fst π j s).symm)
    (b₂.trans (fibreToBaseChanged_snd π j s).symm)
  subst b
  have hp : pt = point j s := by
    apply GrothendieckTopology.Point.hom_ext
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    apply Over.OverMorphism.ext
    exact hpt U x
  subst pt
  intro c
  let N := fibreCoefficientComp (R := R) π j s
  let D := (Γ (pullback π (s ≫ j))).rightDerived q
  have ec : c.hom = N.inv := rfl
  change (stalkMap j s _ ≫ _) ≫ D.map (c.hom.app F) = _
  rw [specialization_stalkToFibre, traitCohomologyToOriginalFibre_eq_pullback, ec]
  simp only [Category.assoc]
  congr 1
  rw [show (fibreCoefficientComp π j s (R := R)).hom = N.hom by rfl]
  erw [← D.map_comp, Iso.hom_inv_id_app]
  exact (congrArg (derivedSectionsPullback _ _ q ≫ ·) (D.map_id _)).trans (Category.comp_id _)

end DimensionGrowth.EtaleBaseChange
