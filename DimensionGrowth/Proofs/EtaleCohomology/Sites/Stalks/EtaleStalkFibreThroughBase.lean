/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherStalkRectangle
import all DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitSpecialization

/-! Evaluate the geometric-fibre map after a change of base, keeping the
original geometric fibre as the endpoint of the second square. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleBaseChange
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {R Ω : Type} [CommRing R] [Field Ω] [IsSepClosed Ω]
local notation "M" => ModuleCat.{0} R
local notation "E" => Spec (CommRingCat.of Ω)
local notation:max "P" p:arg => Scheme.pointSmallEtale p
local notation "Sh" X:arg => Sheaf (Scheme.smallEtaleTopology X) M

section Named
variable {X₀ X₁ X₂ S₀ S₁ S₂ : Scheme.{0}}
  (f₀ : X₀ ⟶ S₀) (f₁ : X₁ ⟶ S₁) (f₂ : X₂ ⟶ S₂)
  (u₁ : S₁ ⟶ S₀) (u₂ : S₂ ⟶ S₁) (v₁ : X₁ ⟶ X₀) (v₂ : X₂ ⟶ X₁)
  (w₁ : v₁ ≫ f₀ = f₁ ≫ u₁) (w₂ : v₂ ≫ f₁ = f₂ ≫ u₂)
  (v : X₂ ⟶ X₀) (hv : v₂ ≫ v₁ = v) (w : v ≫ f₀ = f₂ ≫ (u₂ ≫ u₁))
  (p : Spec (CommRingCat.of Ω) ⟶ S₂) (s : Spec (CommRingCat.of Ω) ⟶ S₁) (r : Spec (CommRingCat.of Ω) ⟶ S₀)
  (h : p ≫ u₂ = s) (k : s ≫ u₁ = r) (l : p ≫ (u₂ ≫ u₁) = r)

private theorem namedRectangle (F : Sh X₀) (q : ℕ) :
    higherOnStalk f₀ (u₂ ≫ u₁) v f₂ w p r l F q =
      higherOnStalk f₀ u₁ v₁ f₁ w₁ s r k F q ≫
        higherOnStalk f₁ u₂ v₂ f₂ w₂ p s h ((arithmeticPullback v₁ M).obj F) q ≫
          (P p).sheafFiber.map (((push f₂ R).rightDerived q).map
            (((arithmeticPullbackComp M v₂ v₁).inv ≫ eqToHom (congrArg (fun a ↦ arithmeticPullback a M) hv)).app F)) := by
  subst v
  simpa only [eqToHom_refl, Category.comp_id] using higherOnStalk_rectangle f₀ f₁ f₂ u₁ u₂ v₁ v₂ w₁ w₂ w p s r h k l F q

end Named

section BaseChange

variable {Y S T : Scheme.{0}} (π : Y ⟶ S) (j : T ⟶ S) (η : Spec (CommRingCat.of Ω) ⟶ T)
local notation "t" => η ≫ j
local notation "W" => pullback π (t)
local notation "a" => pullback.fst π (t)
local notation "b" => pullback.snd π (t)
local notation "v" => pullback.fst π j
local notation "f" => pullback.snd π j

/-- The map from the original geometric fibre to the family after base change. -/
def fibreToBaseChanged : (W) ⟶ pullback π j :=
  pullback.lift (a) ((b) ≫ η) (pullback.condition.trans (Category.assoc _ _ _).symm)

local notation "v₂" => fibreToBaseChanged π j η

omit [IsSepClosed Ω] in
@[reassoc (attr := simp)]
theorem fibreToBaseChanged_fst : (v₂) ≫ (v) = (a) := pullback.lift_fst ..

omit [IsSepClosed Ω] in
@[reassoc (attr := simp)]
theorem fibreToBaseChanged_snd : (v₂) ≫ (f) = (b) ≫ η := pullback.lift_snd ..

/-- Pullback to the original geometric fibre, either directly or through the base-changed family. -/
def fibreCoefficientComp :
    arithmeticPullback (v) M ⋙ arithmeticPullback (v₂) M ≅ arithmeticPullback (a) M :=
  (arithmeticPullbackComp M (v₂) (v)).symm ≪≫
    eqToIso (congrArg (fun d ↦ arithmeticPullback d M) (fibreToBaseChanged_fst π j η))

local notation "coef" F:arg => (arithmeticPullback (v) M).obj F
local notation "point" => Scheme.pointSmallEtale (𝟙 E)
local notation "sections" => (sheafSections (W).smallEtaleTopology M).obj (op (baseObject (W)))

/-- The remaining comparison after base change to the intermediate scheme.
Its target is ordinary cohomology of the original geometric fibre. -/
def traitGermToOriginalFibre (F : Sh Y) (q : ℕ) :
    (P η).sheafFiber.obj (((push (f) R).rightDerived q).obj (coef F)) ⟶
      ((sections).rightDerived q).obj ((arithmeticPullback (a) M).obj F) :=
  higherOnStalk (f) η (v₂) (b) (fibreToBaseChanged_snd π j η) (𝟙 E) η (Category.id_comp η) (coef F) q ≫
    (point).sheafFiber.map (((push (b) R).rightDerived q).map ((fibreCoefficientComp π j η).hom.app F)) ≫
      (pointHigherPush (b) ((arithmeticPullback (a) M).obj F) q).hom

/-- The original stalk-to-fibre comparison factors through the stalk on the
intermediate base. Both factors are defined on the actual higher direct images. -/
theorem stalkToFibre_through_baseChange (F : Sh Y) (q : ℕ) :
    stalkToFibre π F (t) q =
      higherOnStalk π j (v) (f) pullback.condition η (t) rfl F q ≫
        traitGermToOriginalFibre π j η F q := by
  have e := namedRectangle π (f) (b) j η (v) (v₂) pullback.condition (fibreToBaseChanged_snd π j η)
    (a) (fibreToBaseChanged_fst π j η) pullback.condition (𝟙 E) η (t) (Category.id_comp η) rfl
    (Category.id_comp (t)) F q
  rw [stalkToFibre_eq_higherOnStalk, e]
  simp only [traitGermToOriginalFibre, Category.assoc]
  rfl

section StrictLocal

open EtaleSpecialization EtaleCompactSections.HenselianPoint
variable {A : CommRingCat.{0}} [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
  (jT : Spec A ⟶ S) (eT : Spec (CommRingCat.of Ω) ⟶ Spec A)

local notation "pr" => pullback.snd π jT
local notation "β" => pullback.fst π jT
local notation "terminalT" => baseObject (Spec A)

/-- From the cohomology of the family on the strict local base to that of
the original geometric fibre, by taking a germ and applying base change. -/
def traitCohomologyToOriginalFibre (F : Sh Y) (q : ℕ) :=
  let G := (arithmeticPullback (β) M).obj F
  let K := ((push (pr) R).rightDerived q).obj G
  (strictLocalHigherPush A (pr) G q).inv ≫ (strictLocalSections A).hom.app K ≫
    (P eT).toPresheafFiber (terminalT) (Over.homMk eT (Category.comp_id _)) K.obj ≫
      traitGermToOriginalFibre π jT eT F q

/-- Commutativity on the original higher direct image, from its closed stalk
to ordinary cohomology of the original fibre at the composite point. -/
theorem specialization_stalkToFibre (F : Sh Y) (q : ℕ) :
    stalkMap jT eT (((push π R).rightDerived q).obj F) ≫ stalkToFibre π F (eT ≫ jT) q =
      closedHigherStalkToTraitCohomology jT π F q ≫ traitCohomologyToOriginalFibre π jT eT F q := by
  rw [stalkToFibre_through_baseChange, ← Category.assoc, specialization_higherOnStalk]
  simp only [traitCohomologyToOriginalFibre, Category.assoc]

end StrictLocal

end BaseChange

section ClosedFibre

open EtaleSpecialization EtaleCompactSections.HenselianPoint
variable {A : CommRingCat.{0}} [HenselianLocalRing A]
  [IsSepClosed (IsLocalRing.ResidueField A)] {Y S : Scheme.{0}} (π : Y ⟶ S) (j : Spec A ⟶ S)
local notation "s" => localClosedPoint A
local notation "pT" => pullback.snd π j
local notation "vT" => pullback.fst π j

/-- At the closed lift the specialization of étale points is the identity.
This is exactly the defining property of the henselian lift of a neighbourhood. -/
theorem specializationPoint_closed : EtaleSpecialization.point j (s) = 𝟙 _ := by
  apply GrothendieckTopology.Point.hom_ext
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro x
  apply Over.OverMorphism.ext
  exact (lift_spec j V x).2

theorem stalkMap_closed (G : Sheaf S.smallEtaleTopology M) : stalkMap j (s) G = 𝟙 _ := by
  unfold stalkMap
  rw [specializationPoint_closed, GrothendieckTopology.Point.Hom.sheafFiber_id]
  rfl

/-- Taking the germ at the closed point cancels the strictly local sections
identification, leaving precisely the base change at the original closed fibre. -/
theorem traitCohomologyToOriginalFibre_closed (F : Sheaf Y.smallEtaleTopology M) (q : ℕ) :
    traitCohomologyToOriginalFibre π j (s) F q =
      (strictLocalHigherPush A (pT) ((arithmeticPullback (vT) M).obj F) q).inv ≫
        traitGermToOriginalFibre π j (s) F q := by
  let G := ((push (pT) R).rightDerived q).obj ((arithmeticPullback (vT) M).obj F)
  let closedPt := Scheme.pointSmallEtale (s)
  have germ : (strictLocalSections (R := R) A).inv.app G =
      closedPt.toPresheafFiber (baseObject (Spec A)) (Over.homMk (s) (Category.comp_id _)) G.obj := by
    simp [strictLocalSections, closedPt]
  let e := (strictLocalSections (R := R) A).app G
  let c := traitGermToOriginalFibre π j (s) F q
  have cc := congrArg (fun z ↦ e.hom ≫ z ≫ c) germ.symm
  exact congrArg ((strictLocalHigherPush A (pT) ((arithmeticPullback (vT) M).obj F) q).inv ≫ ·)
    (cc.trans (e.hom_inv_id_assoc c))

theorem closedStalkToFibre_through_trait (F : Sheaf Y.smallEtaleTopology M) (q : ℕ) :
    stalkToFibre π F ((s) ≫ j) q =
      closedHigherStalkToTraitCohomology j π F q ≫
        (strictLocalHigherPush A (pT) ((arithmeticPullback (vT) M).obj F) q).inv ≫
          traitGermToOriginalFibre π j (s) F q := by
  simpa only [stalkMap_closed, Category.id_comp, traitCohomologyToOriginalFibre_closed] using
    specialization_stalkToFibre π j (s) F q

end ClosedFibre

end DimensionGrowth.EtaleBaseChange
