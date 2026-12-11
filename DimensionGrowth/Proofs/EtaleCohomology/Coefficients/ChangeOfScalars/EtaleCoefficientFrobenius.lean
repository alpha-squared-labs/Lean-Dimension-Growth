/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleStacksExtensionByZero
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFrobeniusRestrictionMap
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.DerivedGlobalSectionsCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleArithmeticCoverAction

/-! Change of coefficient universe for the pullback by a geometric
automorphism. The comparison uses the restriction of constant sections
on each étale neighbourhood. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open Stacks.Cohomology.CoefficientLift DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleSiteComparison
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab₀" => AddCommGrpCat.{0}
local notation "Ab₁" => AddCommGrpCat.{1}
local notation "U" => AddCommGrpCat.uliftFunctor.{1,0}
local notation "Z₀" => AddCommGrpCat.of (ULift.{0} ℤ)
local notation "Z₁" => AddCommGrpCat.of (ULift.{1} ℤ)

private def liftInteger : Z₁ ⟶ (U).obj Z₀ :=
  AddCommGrpCat.ofHom {
    toFun := fun x ↦ ⟨⟨x.down⟩⟩
    map_zero' := rfl
    map_add' := fun _ _ ↦ rfl }

section Constant
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab₀] [HasSheafify J Ab₁] [J.PreservesSheafification U]

/-- On a constant section the comparison of integer sheaves sends the
integer to the same integer in the larger universe. -/
private theorem constantLift_section (V : Cᵒᵖ) :
    (toSheafify J ((Functor.const Cᵒᵖ).obj Z₁)).app V ≫
      (constantSheafUliftIso.{0,1} J).hom.hom.app V =
    liftInteger ≫ (U).map ((toSheafify J ((Functor.const Cᵒᵖ).obj Z₀)).app V) := by
  let P := (Functor.const Cᵒᵖ).obj Z₀
  let f := (Functor.const Cᵒᵖ).map liftInteger
  change _ ≫ (sheafifyMap J f).app V ≫ (sheafifyComposeIso J U P).hom.app V = _
  have h := NatTrans.congr_app (toSheafify_naturality J f) V
  have g := NatTrans.congr_app (sheafComposeIso_hom_fac J U P) V
  simp only [NatTrans.comp_app] at h g
  rw [← Category.assoc, ← h, Category.assoc]
  exact congrArg (f.app V ≫ ·) g
end Constant

local instance (S : Scheme.{0}) : HasSheafify S.smallEtaleTopology Ab₁ :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance (S : Scheme.{0}) :
    S.smallEtaleTopology.PreservesSheafification U := (smallEtaleCoefficientLiftProperties S).1

local instance (S : Scheme.{0}) : HasExt.{1} (Sheaf S.smallEtaleTopology Ab₁) := by
  let := Sheaf.locallySmall_of_small.{1,1,0,1,2} S.smallEtaleTopology Ab₁
  let := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} S.smallEtaleTopology Ab₁
  exact hasExt_of_enoughInjectives.{1} _
local instance (S : Scheme.{0}) :
    (sheafCompose S.smallEtaleTopology (U)).PreservesInjectiveObjects :=
  (smallEtaleCoefficientLiftProperties S).2
local instance (S : Scheme.{0}) : (sheafCompose S.smallEtaleTopology (U)).Additive :=
  ⟨by intros; rfl⟩
local instance (S : Scheme.{0}) : PreservesFiniteLimits (sheafCompose S.smallEtaleTopology (U)) :=
  uliftSheafCompose_preservesFiniteLimits.{0,1} _
local instance (S : Scheme.{0}) : PreservesFiniteColimits (sheafCompose S.smallEtaleTopology (U)) :=
  uliftSheafCompose_preservesFiniteColimits.{0,1} _

/-- Coefficient comparison on the common small étale site in the two
universes used for the finite-level Frobenius actions. -/
abbrev smallEtaleClassLift {S : Scheme.{0}} (F : Sheaf S.smallEtaleTopology Ab₀) (i : ℕ) :=
  sheafHUliftAddEquiv.{0,0,1,1} S.smallEtaleTopology F i

/-- Every geometric compact cohomology class has a canonical representative
with the Stacks inverse image of the Stacks extension by zero as coefficients. -/
def compactStacksClass {X Y T : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] (f : T ⟶ Y)
    {R : Type} [CommRing R] (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (i : ℕ) :
    ((arithmeticPullback f Ab₀).obj (underlyingAbelian ((extensionByZero j R).obj F))).H.{0} i ≃+
      ((Stacks.EtaleCohomology.etaleAbelianInverseImage.{0,0} f).obj
        ((Stacks.EtaleCohomology.extensionByZero.{0,0} j).obj
          ((sheafCompose X.smallEtaleTopology (U)).obj (underlyingAbelian F)))).H.{1} i :=
  (smallEtaleClassLift _ i).trans
    (((Sheaf.functorH.{1} T.smallEtaleTopology i).mapIso (compactStacksCoefficientIso j R f F).symm).addCommGroupIsoToAddEquiv)

section DerivedSections
local instance (S : Scheme.{0}) : EnoughInjectives (Sheaf S.smallEtaleTopology Ab₁) :=
  Sheaf.enoughInjectives_of_small.{1,1,0,1,2} S.smallEtaleTopology Ab₁
local instance (S : Scheme.{0}) : (Sheaf.Γ S.smallEtaleTopology Ab₁).Additive :=
  Stacks.Cohomology.GlobalSections.additive_Γ.{0,0,1} _

/-- The geometric project groups compute the actual abelian right derived
global sections on the Stacks inverse image of the extension by zero. -/
def compactStacksDerivedSections {X Y T : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] (f : T ⟶ Y)
    {R : Type} [CommRing R] (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (i : ℕ) :
    ((arithmeticPullback f Ab₀).obj (underlyingAbelian ((extensionByZero j R).obj F))).H.{0} i ≃+
      ((Sheaf.Γ T.smallEtaleTopology Ab₁).rightDerived i).obj
        ((Stacks.EtaleCohomology.etaleAbelianInverseImage.{0,0} f).obj
          ((Stacks.EtaleCohomology.extensionByZero.{0,0} j).obj
            ((sheafCompose X.smallEtaleTopology (U)).obj (underlyingAbelian F)))) :=
  (compactStacksClass j f F i).trans
    (((Stacks.Cohomology.GlobalSections.rightDerivedΓIsoFunctorH.{0,0,1} T.smallEtaleTopology i).symm.app _).addCommGroupIsoToAddEquiv)
end DerivedSections

section Restriction
variable {X Y : Scheme.{0}} (a : X ≅ Y)
local notation "JX" => X.smallEtaleTopology
local notation "JY" => Y.smallEtaleTopology
local notation "LX" => sheafCompose (JX) (U)
local notation "LY" => sheafCompose (JY) (U)
local notation "P₀" => isoRestriction a (Ab₀)
local notation "P₁" => isoRestriction a (Ab₁)
local notation "c₀" => isoRestrictionConstant a (Ab₀) (Z₀)
local notation "c₁" => isoRestrictionConstant a (Ab₁) (Z₁)
private theorem restrictConstant_section (A : Type*) [Category* A]
    [HasWeakSheafify (JX) A] [HasWeakSheafify (JY) A] (M : A) (V : X.Etaleᵒᵖ) :
    (toSheafify (JX) ((Functor.const X.Etaleᵒᵖ).obj M)).app V ≫
      (isoRestrictionConstant a A M).hom.app V =
      (toSheafify (JY) ((Functor.const Y.Etaleᵒᵖ).obj M)).app ((openSite a.hom).op.obj V) :=
  NatTrans.congr_app (toSheafify_sheafifyLift (JX) _ _) V

/-- The two orders of lifting integer coefficients and pulling back by
a scheme isomorphism agree as maps of constant sheaves. -/
theorem coefficientLift_restrictionConstant :
    (constantSheafUliftIso.{0,1} (JX)).hom ≫ (LX).map (c₀) =
      (c₁) ≫ (P₁).map (constantSheafUliftIso.{0,1} (JY)).hom := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (JX) _ _ ((LX).obj ((P₀).obj ((constantSheaf (JY) Ab₀).obj Z₀))).property
  apply NatTrans.ext
  funext V
  change _ ≫ (constantSheafUliftIso.{0,1} (JX)).hom.hom.app V ≫
      (U).map ((c₀).hom.app V) = _ ≫ (c₁).hom.app V ≫
      (constantSheafUliftIso.{0,1} (JY)).hom.hom.app ((openSite a.hom).op.obj V)
  rw [← Category.assoc, constantLift_section, Category.assoc, ← Functor.map_comp,
    restrictConstant_section]
  symm
  rw [← Category.assoc, restrictConstant_section, constantLift_section]

/-- In every degree, the coefficient-universe comparison intertwines the
two geometric pullbacks, computed using restriction on their respective sites. -/
theorem coefficientLift_isoPullback (F : Sheaf (JY) Ab₀) (i : ℕ) (x : F.H.{0} i) :
    sheafHUliftAddEquiv.{0,0,1,1} (JX) ((P₀).obj F) i
      (Sheaf.H.pullback (P₀) (c₀) F i x) =
    Sheaf.H.pullback (P₁) (c₁) ((LY).obj F) i (sheafHUliftAddEquiv.{0,0,1,1} (JY) F i x) := by
  rw [coefficientLift_apply, Sheaf.H.pullback_apply, Sheaf.H.pullback_apply, coefficientLift_apply]
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  rw [coefficientLift_restrictionConstant a, ← Ext.comp_mapExactFunctor, ← Ext.comp_mapExactFunctor]
  rfl
end Restriction

section Action
variable {X : Scheme.{0}} (a : X ≅ X)
local notation "J" => X.smallEtaleTopology
local notation "L" => sheafCompose (J) (U)
local notation "P₀" => isoRestriction a (Ab₀)
local notation "P₁" => isoRestriction a (Ab₁)
local notation "c₁" => isoRestrictionConstant a (Ab₁) (Z₁)

/-- The geometric action on the lifted sheaf, using pullback of cohomology
in the upper universe and the original descent map on coefficients. -/
def liftedDescentAction {F : Sheaf (J) Ab₀} (d : (P₀).obj F ⟶ F) (i : ℕ) :
    ((L).obj F).H.{1} i →+ ((L).obj F).H.{1} i :=
  (Sheaf.H.map ((L).map d) i).comp (Sheaf.H.pullback (P₁) (c₁) ((L).obj F) i)

open Stacks.EtaleCohomology
variable (g : X ⟶ X) (e : smallEtaleBaseChange g ≅ etaleBaseChange a.hom)

/-- Apply the Stacks restriction along the scheme map and then descend the
lifted coefficients using the given map of small sheaves. -/
def stacksDescentAction {F : Sheaf (J) Ab₀} (d : (P₀).obj F ⟶ F) (i : ℕ) :
    ((L).obj F).H.{1} i →+ ((L).obj F).H.{1} i :=
  (Sheaf.H.map ((stacksRestrictionIso g a e Ab₁).hom.app ((L).obj F) ≫ (L).map d) i).comp
    (etaleCohomologyRestrictionMap.{0,0,1} g ((L).obj F) i)

/-- The equality of the two cohomological pullbacks persists after applying
the given descent map. -/
theorem stacksDescentAction_eq {F : Sheaf (J) Ab₀} (d : (P₀).obj F ⟶ F) (i : ℕ) :
    stacksDescentAction a g e d i = liftedDescentAction a d i := by
  ext x
  change Sheaf.H.map (_ ≫ (L).map d) i _ = Sheaf.H.map ((L).map d) i _
  rw [Sheaf.H.map_comp_apply]
  exact congrArg (Sheaf.H.map ((L).map d) i)
    (stacksRestrictionMap_eq_isoPullback g a e ((L).obj F) i x)

variable {Y : Scheme.{0}} (f : X ⟶ Y) (ha : a.hom ≫ f = f)
local notation "pb" => arithmeticPullback f Ab₀
local notation "descent" => (deckArithmeticIso f a ha Ab₀).hom

/-- The upper action applied to the lift of a class is the lift of the
project's deck operator, including its coefficient descent. -/
theorem coefficientLift_deckCohomology (F : Sheaf Y.smallEtaleTopology Ab₀) (i : ℕ)
    (x : ((pb).obj F).H.{0} i) :
    sheafHUliftAddEquiv.{0,0,1,1} (J) _ i ((deckCohomology f a ha i).app F x) =
      liftedDescentAction a ((descent).app F) i (sheafHUliftAddEquiv.{0,0,1,1} (J) _ i x) := by
  change sheafHUliftAddEquiv.{0,0,1,1} (J) _ i (Sheaf.H.map ((descent).app F) i _) = _
  rw [coefficientLift_map]
  exact congrArg (Sheaf.H.map ((L).map ((descent).app F)) i)
    (coefficientLift_isoPullback a ((pb).obj F) i x)
end Action

end DimensionGrowth.EtaleSiteComparison
