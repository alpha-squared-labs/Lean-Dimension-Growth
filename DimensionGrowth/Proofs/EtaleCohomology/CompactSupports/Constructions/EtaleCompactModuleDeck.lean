/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactModuleExt

/-! The arithmetic deck identification on the actual module inverse
image of the extension by zero, compared with the descent on the
original compact abelian sheaf. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology

namespace DimensionGrowth.EtaleSiteComparison
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y T : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] (R : Type) [CommRing R]
  (f : T ⟶ Y) (a : T ≅ T) (ha : a.hom ≫ f = f)
local notation "J" => T.smallEtaleTopology
local notation "M" => ModuleCat.{1} R
local notation "A" => AddCommGrpCat.{1}
local notation "U" => sheafCompose (J) (forget₂ (M) (A))
local notation "L" => sheafCompose (J) AddCommGrpCat.uliftFunctor.{1,0}
local notation "P" => isoRestriction a (A)
local notation "PM" => isoRestriction a (M)
local notation "N" => geometricCompactModule j R f
local notation "E" => geometricCompactCoefficientComparison j R f
local notation "C" => (extensionByZero j R ⋙ sheafCompose Y.smallEtaleTopology
  (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}))

/-- The original deck descent on the lifted underlying sheaf of the
geometric compact coefficients. -/
def geometricCompactAbelianDeck : ((N) ⋙ (PM)) ⋙ (U) ≅ (N) ⋙ (U) :=
  Functor.isoWhiskerRight (E).symm (P) ≪≫
    Functor.isoWhiskerLeft (C) (Functor.isoWhiskerRight (deckArithmeticIso f a ha AddCommGrpCat.{0}) (L)) ≪≫ (E)

theorem geometricCompactAbelianDeck_app (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) :
    (geometricCompactAbelianDeck j R f a ha).hom.app F =
      (P).map ((E).inv.app F) ≫
        (L).map ((deckArithmeticIso f a ha AddCommGrpCat.{0}).hom.app (compactAbelianSheaf j F)) ≫
        (E).hom.app F := by
  rfl

local instance compactDeckModuleLimits : HasLimitsOfSize.{0,0} M := hasLimitsOfSizeOfUnivLE _
local instance compactDeckAbSheafify : HasSheafify (J) (A) :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _

local notation "N₀" => sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} R) ⋙
  etaleModuleExtensionByZero.{0,0} R j
local notation "UY" => sheafCompose Y.smallEtaleTopology (forget₂ (M) (A))

/-- Canonical module descent for the geometric inverse image of the
arithmetic extension by zero. -/
@[expose] def geometricCompactModuleDeck (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) :
    (PM).obj ((N).obj F) ≅ (N).obj F :=
  (deckArithmeticIso f a ha (M)).app ((N₀).obj F)

theorem geometricCompactModuleDeck_eq_arithmetic (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) :
    (geometricCompactModuleDeck j R f a ha F).hom =
      (deckArithmeticIso f a ha (M)).hom.app ((N₀).obj F) := rfl

/-- On underlying sheaves, canonical module descent agrees with the
deck action constructed before either coefficient change. -/
theorem geometricCompactModuleDeck_forget (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) :
    (U).map (geometricCompactModuleDeck j R f a ha F).hom =
      (geometricCompactAbelianDeck j R f a ha).hom.app F := by
  let F₀ := compactAbelianSheaf j F
  let l := (coefficientLiftArithmeticPullback f).app F₀
  let c := (UY).map ((coefficientLiftStacksModuleExtensionByZero j R).inv.app F)
  let m := (moduleArithmeticPullbackForget R f).app ((N₀).obj F)
  let d := (L).map ((deckArithmeticIso f a ha AddCommGrpCat.{0}).hom.app F₀)
  let u := (deckArithmeticIso f a ha (M)).hom.app ((N₀).obj F)
  let δ := (deckArithmeticIso f a ha (A)).hom
  have hl := coefficientLiftArithmeticPullback_deck f a ha F₀
  change (P).map l.hom ≫ d = δ.app _ ≫ l.hom at hl
  have hi : (P).map l.inv ≫ δ.app _ = d ≫ l.inv := by
    apply ((P).mapIso l).inv_comp_eq.mpr
    change _ = (P).map l.hom ≫ d ≫ l.inv
    rw [← Category.assoc, hl, Category.assoc, l.hom_inv_id]
    exact (Category.comp_id _).symm
  have hc := δ.naturality c
  change (P).map ((arithmeticPullback f (A)).map c) ≫ δ.app _ =
    δ.app _ ≫ (arithmeticPullback f (A)).map c at hc
  have hm := moduleArithmeticPullbackForget_deck R f a ha ((N₀).obj F)
  change (P).map m.hom ≫ (U).map u = δ.app _ ≫ m.hom at hm
  rw [geometricCompactAbelianDeck_app]
  apply ((P).mapIso ((E).app F)).eq_inv_comp.mpr
  change (P).map (geometricCompactCoefficientIso j R f F).hom ≫ (U).map u =
    d ≫ (geometricCompactCoefficientIso j R f F).hom
  rw [geometricCompactCoefficientIso_factor]
  change (P).map (l.inv ≫ (arithmeticPullback f (A)).map c ≫ m.hom) ≫ (U).map u =
    d ≫ l.inv ≫ (arithmeticPullback f (A)).map c ≫ m.hom
  simp only [Functor.map_comp, Category.assoc]
  erw [hm, ← Category.assoc ((P).map ((arithmeticPullback f (A)).map c)), hc, Category.assoc,
    ← Category.assoc ((P).map l.inv), hi, Category.assoc]

end DimensionGrowth.EtaleSiteComparison
