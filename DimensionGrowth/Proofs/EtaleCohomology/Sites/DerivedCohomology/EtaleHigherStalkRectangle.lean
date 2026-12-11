/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChangeRectangle
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleBaseChangeStalkCoherence
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperBaseChangeFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitStalkSections
import all DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitStalkSections

/-! Geometric-stalk evaluation of the actual higher base-change square.
The named geometric point and the projected point give the same stalk
comparison after transport along their specified equality. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleBaseChange
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {R Ω : Type} [CommRing R] [Field Ω] [IsSepClosed Ω]
local notation "M" => ModuleCat.{0} R
local notation "E" => Spec (.of Ω)
local notation:max "P" p:arg => Scheme.pointSmallEtale p
local notation "I" p:arg f:arg q:arg h:arg => arithmeticPointStalkIso («A» := M) p f q h
local notation "Sh" X:arg => Sheaf (Scheme.smallEtaleTopology X) M

/-- The explicit lift of an étale neighbourhood gives the standard stalk
identification for the arithmetic inverse image. -/
theorem pointStalkIso_eq_pullbackStalk {X Y : Scheme.{0}} (f : X ⟶ Y) (p : E ⟶ X) :
    (I p f (p ≫ f) rfl) = arithmeticPullbackStalk f M p := by
  have e : arithmeticPointFiberIso p f (p ≫ f) rfl = EtaleSpecialization.pointFibreIso f p := by
    apply Iso.ext
    apply NatTrans.ext
    funext V
    apply ConcreteCategory.hom_ext
    intro x
    apply Over.OverMorphism.ext
    exact (EtaleSpecialization.pointFibreIso_hom_left f p V x).symm
  unfold arithmeticPointStalkIso
  rw [e]
  rfl

/-- Transport to a named projection of the geometric point. -/
theorem pointStalkIso_named {X Y : Scheme.{0}} (f : X ⟶ Y) (p : E ⟶ X) (r : E ⟶ Y) (h : p ≫ f = r) :
    (I p f r h) = arithmeticPullbackStalk f M p ≪≫
      eqToIso (congrArg (fun z ↦ (P z).sheafFiber (A := M)) h) := by
  subst r
  simpa using pointStalkIso_eq_pullbackStalk (R := R) f p

/-- Evaluate the higher base-change map of a named square on a geometric stalk. -/
def higherOnStalk {X Y X' Y' : Scheme.{0}} (f : X ⟶ Y) (g : Y' ⟶ Y) (a : X' ⟶ X)
    (b : X' ⟶ Y') (w : a ≫ f = b ≫ g) (p : E ⟶ Y') (r : E ⟶ Y) (pr : p ≫ g = r)
    (F : Sh X) (q : ℕ) :
    (P r).sheafFiber.obj (((push f R).rightDerived q).obj F) ⟶
      (P p).sheafFiber.obj (((push b R).rightDerived q).obj ((arithmeticPullback a M).obj F)) :=
  (I p g r pr).inv.app (((push f R).rightDerived q).obj F) ≫
    ((P p).sheafFiber (A := M)).map (higher f g a b w F q)

/-- On the square of an actual geometric fibre the named-stalk map followed
by the identification with global cohomology is the SGA 4 stalk-to-fibre map. -/
theorem stalkToFibre_eq_higherOnStalk {X Y : Scheme.{0}} (f : X ⟶ Y) (F : Sh X) (s : E ⟶ Y) (q : ℕ) :
    stalkToFibre f F s q =
      higherOnStalk (R := R) (Ω := Ω) f s (pullback.fst f s) (pullback.snd f s) pullback.condition
        (𝟙 E) s (Category.id_comp s) F q ≫
      (pointHigherPush (pullback.snd f s) ((arithmeticPullback (pullback.fst f s) M).obj F) q).hom := by
  unfold higherOnStalk
  rw [pointStalkIso_named]
  simp only [stalkToFibre, stalkToFibreNat, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.assoc]
  rfl

section Rectangle

variable {X₀ X₁ X₂ S₀ S₁ S₂ : Scheme.{0}}
  (f₀ : X₀ ⟶ S₀) (f₁ : X₁ ⟶ S₁) (f₂ : X₂ ⟶ S₂)
  (u₁ : S₁ ⟶ S₀) (u₂ : S₂ ⟶ S₁) (v₁ : X₁ ⟶ X₀) (v₂ : X₂ ⟶ X₁)
  (w₁ : v₁ ≫ f₀ = f₁ ≫ u₁) (w₂ : v₂ ≫ f₁ = f₂ ≫ u₂)
  (w : (v₂ ≫ v₁) ≫ f₀ = f₂ ≫ (u₂ ≫ u₁))
  (p : Spec (CommRingCat.of Ω) ⟶ S₂) (s : Spec (CommRingCat.of Ω) ⟶ S₁) (r : Spec (CommRingCat.of Ω) ⟶ S₀)
  (h : p ≫ u₂ = s) (k : s ≫ u₁ = r) (l : p ≫ (u₂ ≫ u₁) = r)

/-- For two squares and three compatible geometric points, the induced stalk
maps compose after the canonical change of coefficient on the last fibre. -/
theorem higherOnStalk_rectangle (F : Sh X₀) (q : ℕ) :
    higherOnStalk f₀ (u₂ ≫ u₁) (v₂ ≫ v₁) f₂ w p r l F q =
      higherOnStalk f₀ u₁ v₁ f₁ w₁ s r k F q ≫
        higherOnStalk f₁ u₂ v₂ f₂ w₂ p s h ((arithmeticPullback v₁ M).obj F) q ≫
          ((P p).sheafFiber (A := M)).map (((push f₂ R).rightDerived q).map ((arithmeticPullbackComp M v₂ v₁).inv.app F)) := by
  let H := ((push f₀ R).rightDerived q).obj F
  let x := higher f₀ u₁ v₁ f₁ w₁ F q
  have hc := pointStalk_pullbackComp u₂ u₁ p s r h k l H
  have hn := (I p u₂ s h).inv.naturality x
  unfold higherOnStalk
  rw [higher_rectangle (R := R) f₀ f₁ f₂ u₁ u₂ v₁ v₂ w₁ w₂ w, Functor.map_comp, ← Category.assoc, hc]
  simp only [Functor.map_comp, Category.assoc]
  exact congrArg ((I s u₁ r k).inv.app H ≫ ·) ((reassoc_of% hn.symm) _)

end Rectangle

section StrictLocal

open EtaleSpecialization EtaleCompactSections.HenselianPoint
variable {A : CommRingCat.{0}} [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
  {S Y : Scheme.{0}} (j : Spec A ⟶ S) (η : Spec (CommRingCat.of Ω) ⟶ Spec A) (π : Y ⟶ S)
local notation "pT" => pullback.snd π j
local notation "vT" => pullback.fst π j
local notation "baseT" => baseObject (Spec A)

/-- The first square over the strict local base is precisely the map appearing
in the factorization of specialization through cohomology of the total space. -/
theorem specialization_higherOnStalk (F : Sh Y) (q : ℕ) :
    let H := ((push π R).rightDerived q).obj F
    let G := (arithmeticPullback (vT) M).obj F
    let K := ((push (pT) R).rightDerived q).obj G
    stalkMap j η H ≫ higherOnStalk π j (vT) (pT) pullback.condition η (η ≫ j) rfl F q =
      closedHigherStalkToTraitCohomology j π F q ≫ (strictLocalHigherPush A (pT) G q).inv ≫
        (strictLocalSections A).hom.app K ≫
          (P η).toPresheafFiber (baseT) (Over.homMk η (Category.comp_id _)) K.obj := by
  dsimp only
  unfold higherOnStalk
  rw [pointStalkIso_eq_pullbackStalk, ← Category.assoc]
  exact higherStalkMap_through_traitCohomology j η π F q

end StrictLocal

end DimensionGrowth.EtaleBaseChange
