/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientPullbackUnit
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientAdjunction
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisSheafSections
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BoundedSiteSectionPullbackTransfer

/-! Ordinary sections of the inverse image of a small module sheaf can be
lifted in the Stacks category of sheaves of sets. The comparison respects
the actual section supplied by each étale chart. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EtaleBaseChange
open EtaleCompactSections EtaleSiteComparison Stacks.EtaleCohomology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {X Y : Scheme.{0}} (f : Y ⟶ X) {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "B" => AddCommGrpCat.{1}
local notation "A" => AddCommGrpCat.{0}
local notation "U" => forget₂ (M) (A)
local notation "L" T:arg => sheafCompose (Scheme.smallEtaleTopology T) AddCommGrpCat.uliftFunctor.{1,0}
local notation "Q" T:arg => sheafCompose (Scheme.smallEtaleTopology T) (forget (B))
local notation "G" => etaleBaseChange f
local notation "P" C:arg => (G).sheafPushforwardContinuous C X.smallEtaleTopology Y.smallEtaleTopology
local notation "ad" C:arg => (G).sheafAdjunctionContinuous C X.smallEtaleTopology Y.smallEtaleTopology
local instance : (forget (B)).PreservesLeftKanExtensions (Stacks.EtaleCohomology.smallEtaleBaseChange f).op :=
  AlgebraicGeometry.SmallEtale.preservesLeftKanExtensions_forget_smallEtaleBaseChange_max.{0,0} f

/-- Underlying sets in the coefficient universe of the Stacks étale site. -/
abbrev liftedModuleSets (T : Scheme.{0}) (R : Type) [CommRing R] :=
  sheafCompose T.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}) ⋙
    sheafCompose T.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0} ⋙
    sheafCompose T.smallEtaleTopology (forget AddCommGrpCat.{1})

/-- The underlying-set comparison is an isomorphism for arbitrary scheme maps. -/
def strictModuleSetPullback (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) :
    (smallEtaleInverseImage.{0,0} f).obj ((liftedModuleSets X R).obj F) ≅
      (liftedModuleSets Y R).obj ((arithmeticPullback f M).obj F) :=
  asIso ((Stacks.EtaleCohomology.coefficientPullbackTwoSquare (Stacks.EtaleCohomology.smallEtaleBaseChange f) X.smallEtaleTopology
    Y.smallEtaleTopology (forget (B))).app ((L X).obj (underlyingAbelian F))) ≪≫
  (Q Y).mapIso ((coefficientLiftStacksInverseImage f).app (underlyingAbelian F)) ≪≫
  ((L Y) ⋙ (Q Y)).mapIso ((arithmeticPullbackForget f).app F)

private theorem smallModuleForget_unit (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) :
    (ad A).unit.app (underlyingAbelian F) ≫ (P A).map ((arithmeticPullbackForget f).hom.app F) =
      (sheafCompose X.smallEtaleTopology (U)).map ((ad M).unit.app F) := by
  have : (U).IsLeftAdjoint := inferInstanceAs ((ModuleCat.restrictScalars.{0} (Int.castRingHom R) ⋙
    forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).IsLeftAdjoint)
  let adj := Adjunction.ofIsLeftAdjoint (U)
  have := adj.isRightAdjoint
  exact pullbackCoefficientAdjunction_unit X.smallEtaleTopology adj Y.smallEtaleTopology (G) F

/-- In the underlying-set comparison the unit of inverse image induces the
original module pullback unit at every étale object. -/
theorem strictModuleSetPullback_unit (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) :
    (smallEtaleInverseImageAdjunction.{0,0} f).unit.app ((liftedModuleSets X R).obj F) ≫
      ((etaleBaseChange f).sheafPushforwardContinuous (Type 1) X.smallEtaleTopology Y.smallEtaleTopology).map
        (strictModuleSetPullback f F).hom =
      (liftedModuleSets X R).map ((ad M).unit.app F) := by
  let U₁ := (Stacks.EtaleCohomology.coefficientPullbackTwoSquare (Stacks.EtaleCohomology.smallEtaleBaseChange f) X.smallEtaleTopology
    Y.smallEtaleTopology (forget (B))).app ((L X).obj (underlyingAbelian F))
  let U₂ := (coefficientLiftStacksInverseImage f).hom.app (underlyingAbelian F)
  let U₃ := (arithmeticPullbackForget (R := R) f).hom.app F
  let η := (smallEtaleInverseImageAdjunction.{0,0} f).unit.app ((liftedModuleSets X R).obj F)
  change η ≫ (P (Type 1)).map (U₁ ≫ (Q Y).map U₂ ≫ ((L Y) ⋙ (Q Y)).map U₃) = _
  rw [Functor.map_comp, ← Category.assoc]
  have h₁ := Stacks.Sites.coefficientPullbackTwoSquare_unit (Stacks.EtaleCohomology.smallEtaleBaseChange f)
    X.smallEtaleTopology Y.smallEtaleTopology (forget (B)) ((L X).obj (underlyingAbelian F))
  rw [show η ≫ (P (Type 1)).map U₁ = _ from h₁]
  let η₂ := (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (G) (B)
    X.smallEtaleTopology Y.smallEtaleTopology).unit.app ((L X).obj (underlyingAbelian F))
  change (Q X).map η₂ ≫ (Q X).map ((P B).map (U₂ ≫ (L Y).map U₃)) = _
  rw [← Functor.map_comp, Functor.map_comp (P B), ← Category.assoc]
  have h₂ := coefficientLiftStacksInverseImage_unit f (underlyingAbelian F)
  rw [show η₂ ≫ (P B).map U₂ = _ from h₂]
  change (Q X).map ((L X).map ((ad A).unit.app (underlyingAbelian F)) ≫ (L X).map ((P A).map U₃)) = _
  rw [← Functor.map_comp, show (ad A).unit.app (underlyingAbelian F) ≫ (P A).map U₃ = _ from smallModuleForget_unit f F]
  rfl

end DimensionGrowth.EtaleBaseChange
