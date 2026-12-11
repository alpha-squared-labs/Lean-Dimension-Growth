/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ZariskiRestrictionSheaf
public import TauCeti.AlgebraicGeometry.Sites.Etale.Opens
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Sites.GlobalSections

/-! Restriction to Zariski opens preserves injective abelian sheaves. Its left
adjoint is computed by taking the image of an étale neighbourhood and
sheafifying. Restriction also preserves global sections, naturally. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace DimensionGrowth
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0})
local notation "Ab" => AddCommGrpCat.{1}
local notation "J" => Opens.grothendieckTopology X
local notation "K" => X.smallEtaleTopology
local notation "ε" => (AlgebraicGeometry.opensToEtale X).sheafPushforwardContinuous Ab J K

/-- The inverse-image functor on abelian sheaves is left exact: precomposition
with the étale image functor and sheafification both preserve finite limits. -/
theorem fourierZariskiRestriction_preservesInjectives [HasSheafify K Ab] :
    (ε).PreservesInjectiveObjects := by
  let P := (Functor.whiskeringLeft X.Etaleᵒᵖ X.Opensᵒᵖ Ab).obj (Scheme.etaleToOpens X).op
  let L := sheafToPresheaf J Ab ⋙ P ⋙ presheafToSheaf K Ab
  let comparison : Scheme.etaleToOpens X ⊣ AlgebraicGeometry.opensToEtale X := Scheme.etaleToOpensAdjunction X
  let adj : L ⊣ (ε) := ((comparison.op.whiskerLeft Ab).comp (sheafificationAdjunction K Ab)).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf J Ab) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)
  have : PreservesFiniteLimits L := by dsimp [L,P]; infer_instance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj

private def fourierZariskiEtaleTop :
    IsTerminal ((AlgebraicGeometry.opensToEtale X).obj ⊤) :=
  IsTerminal.ofUniqueHom (fun W ↦ homToOpensToEtale W ⊤ (by simp)) (fun _ _ ↦ Subsingleton.elim _ _)

private def fourierZariskiEtaleId : IsTerminal (Scheme.Etale.mk (𝟙 X)) :=
  IsTerminal.ofUniqueHom (fun W ↦ MorphismProperty.Over.homMk W.hom (Category.comp_id W.hom))
    (fun W h ↦ MorphismProperty.Over.Hom.ext (by
      have w : h.left ≫ 𝟙 X = W.hom := MorphismProperty.Over.w h
      exact (Category.comp_id _).symm.trans w))

/-- The restricted sheaf on the largest open and the original sheaf on the
identity étale neighbourhood have naturally isomorphic groups of sections. -/
@[no_expose] def fourierZariskiRestriction_globalSections :
    (ε) ⋙ (sheafSections J Ab).obj (op (⊤ : X.Opens)) ≅
      (sheafSections K Ab).obj (op (Scheme.Etale.mk (𝟙 X))) :=
  (sheafSections K Ab).mapIso ((fourierZariskiEtaleTop X).uniqueUpToIso (fourierZariskiEtaleId X)).symm.op

/-- Global sections after Zariski restriction agree naturally with étale
global sections, as functors to abelian groups in the Stacks universe. -/
@[no_expose] def fourierZariskiRestriction_Γ [HasSheafify J Ab] [HasSheafify K Ab] :
    (ε) ⋙ Sheaf.Γ J Ab ≅ Sheaf.Γ K Ab :=
  Functor.isoWhiskerLeft (ε) (Sheaf.ΓNatIsoSheafSections J Ab (show IsTerminal (⊤ : X.Opens) from isTerminalTop)) ≪≫
    fourierZariskiRestriction_globalSections X ≪≫ (Sheaf.ΓNatIsoSheafSections K Ab (fourierZariskiEtaleId X)).symm

end DimensionGrowth
