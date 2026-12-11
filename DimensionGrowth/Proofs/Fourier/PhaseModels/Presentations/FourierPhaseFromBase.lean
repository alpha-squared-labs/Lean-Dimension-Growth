/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierDerivedConstantComposition
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPulledTensorAction
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseUpperDescent
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseTensorAction

/-! Comparing deck transformations on the original phase using the descent
of both tensor factors from the base of its finite cover. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open scoped CategoryTheory.Prod
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits etaleRingedPullbackOnHomotopy_hasLeftDerivedFunctor
  RingedSite.hasSheafCompose_forget₂_ringCat Deligne.smallEtaleModuleLift_preservesSheafification
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

private theorem equivariantComp {C : Type*} [Category* C] (P : C ⥤ C) {A B E : C}
    (f : A ⟶ B) (g : B ⟶ E) {u : P.obj A ⟶ A} {v : P.obj B ⟶ B} {w : P.obj E ⟶ E}
    (hf : u ≫ f = P.map f ≫ v) (hg : v ≫ g = P.map g ≫ w) :
    u ≫ (f ≫ g) = P.map (f ≫ g) ≫ w := by
  rw [← Category.assoc,hf,Category.assoc,hg,P.map_comp,Category.assoc]

private theorem equivariantInv {C : Type*} [Category* C] (P : C ⥤ C) {A B : C} (z : A ≅ B)
    {u : P.obj A ⟶ A} {v : P.obj B ⟶ B} (h : u ≫ z.hom = P.map z.hom ≫ v) :
    v ≫ z.inv = P.map z.inv ≫ u := by
  apply (cancel_mono z.hom).mp
  rw [Category.assoc,z.inv_hom_id,Category.comp_id,Category.assoc,h,← Category.assoc,← P.map_comp,
    z.inv_hom_id,P.map_id,Category.id_comp]

private theorem observationTransport {C Z : Type*} [Category* C] [Category* Z]
    (O : C ⥤ Z) {A B : C} (j : A ≅ B) (a : A ⟶ A) (b : B ⟶ B)
    (h : a ≫ j.hom = j.hom ≫ b) (hb : O.map b = 𝟙 _) : O.map a = 𝟙 _ := by
  apply (cancel_mono (O.mapIso j).hom).mp
  change O.map a ≫ O.map j.hom = 𝟙 _ ≫ O.map j.hom
  rw [← O.map_comp,h,O.map_comp,hb,Category.comp_id,Category.id_comp]

open ArtinSchreierTwist EtaleCompactSections
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A] [Nontrivial A] (r : A)
    (Λ : Type) [CommRing Λ]
local notation "V" => siteObject k r (finiteEtale_fibre k A r).1
local notation "X" => (V).left
local notation "π" => (V).hom
local notation "d" a:arg => coverDeckSchemeIso (V) (siteDeckIso r (finiteEtale_fibre k A r).1 a).symm
local notation "hd" a:arg => MorphismProperty.Over.w (siteDeckIso r (finiteEtale_fibre k A r).1 a).inv
local notation "P" f:arg => etaleModuleDerivedInverseImage.{0,0} Λ f
local notation "s" => DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ (X)) 0
local notation "z" => (s).mapIso ((constantCommuteCompose (X).smallEtaleTopology
    (ModuleCat.uliftFunctor.{1,0} Λ)).app (ModuleCat.of Λ Λ))

local notation "Y" => Spec (.of A)
local notation "B" S:arg => (DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ S) 0).obj
  (Stacks.Cohomology.GlobalSections.constantModuleSheaf.{0} Λ (Scheme.smallEtaleTopology S))
local notation "E" => (s).obj ((sheafCompose (X).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} Λ)).obj
  ((constantSheaf (X).smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ)))
local notation "γ" => phasePullbackAdjunctionIso Λ (π)
local notation "F" => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ (π)
local notation "ν" f:arg => etaleDerivedInverseImageSingleConstantIso.{0,0} Λ f

/-- The lifted phase coefficient is the pullback of the standard constant
complex on the base, in the coordinates of the projection formula. -/
def phaseCoefficientFromBase : (P (π)).obj (B (Y)) ≅ (E) :=
  (γ).app (B (Y)) ≪≫ (ν (π)) ≪≫ (z).symm

/-- One isomorphism from the pullback of the coefficient works for all
translations, including their actual action on the lifted phase unit. -/
theorem phaseCoefficientFromBase_equivariant (a : k) :
    deckProjectionInputDescent Λ (π) (d a).hom (hd a) (B (Y)) ≫ (phaseCoefficientFromBase (k := k) r Λ).hom =
      (P (d a).hom).map (phaseCoefficientFromBase (k := k) r Λ).hom ≫ phaseTensorUnitDescent r Λ a := by
  have geom := phaseDerivedConstant_deck Λ (π) (d a).hom (hd a)
  let Q := P (d a).hom
  change _ ≫ ((γ).hom.app _ ≫ (ν (π)).hom ≫ (z).inv) = Q.map _ ≫ _
  exact equivariantComp Q _ _ (deckProjectionInput_geometric Λ (π) (d a).hom (hd a) (B (Y)))
    (equivariantComp Q _ _ geom (equivariantInv Q (z) (phaseTensorUnitDescent_constant r Λ a)))

local notation "sh" S:arg => EtaleModules.{0,0} Λ S
local notation "cmp" K':arg => phaseTensorPulledIso Λ (π) (phaseCoefficientFromBase (k := k) r Λ) K'

/-- After any observation fixing geometric descent of the input, the
observed upstairs tensor action has the same value for every translation. -/
theorem phaseUpperTensor_eq_of_geometric {U : Scheme.{0}} (h : (Y) ⟶ U) (K : DerivedCategory (sh U))
    (a b : k) {Z : Type*} [Category* Z] (O : DerivedCategory (sh (Y)) ⥤ Z)
    (fixed : ∀ t : k, letI := phaseDerivedCoverFinite (k := k) r
      O.map (finiteDerivedDeckAction Λ (π) (d t) (hd t) ((P ((π) ≫ h)).obj K)
        (deckPullbackAt Λ ((π) ≫ h) (d t).hom
          ((Category.assoc _ _ _).symm.trans (congrArg (fun m => m ≫ h) (hd t))) K).hom) = 𝟙 _) :
    O.map (phaseUpperTensorAction r Λ ((P h).obj K) a) = O.map (phaseUpperTensorAction r Λ ((P h).obj K) b) := by
  let := phaseDerivedCoverFinite (k := k) r
  let K₀ := (P h).obj K
  let j := (etaleDerivedTensorLeftUnitIso Λ (Y) (etaleDerivedEquivalenceSingleConstantIso Λ (Y))).app K₀
  let eqv := deckProjectionInputIso Λ (π) h K
  let obs := fun t : k => O.map (phaseUpperTensorAction r Λ K₀ t)
  let Z₀ := O.map (((F).mapIso (cmp K₀)).inv ≫ (F).map ((P (π)).map (deckProjectionBaseIso Λ (B (Y)) K₀).hom) ≫
    ((F).mapIso (cmp K₀)).hom)
  have value (t : k) : obs t = Z₀ := by
    have hover : (d t).hom ≫ ((π) ≫ h) = (π) ≫ h :=
      (Category.assoc _ _ _).symm.trans (congrArg (fun m => m ≫ h) (hd t))
    have geometry := deckProjectionInput_comp Λ (π) (d t).hom (hd t) h hover K
    have move := finiteDerivedDeckAction_naturality Λ (π) (d t) (hd t) eqv.hom _ _ geometry
    apply phasePulledTensor_observed Λ (π) (d t) (hd t) (phaseCoefficientFromBase (k := k) r Λ) K₀
      (phaseTensorUnitDescent r Λ t) (phaseCoefficientFromBase_equivariant r Λ t) j O
    exact observationTransport O ((F).mapIso eqv) _ _ move (fixed t)
  exact (value a).trans (value b).symm
end DimensionGrowth.Fourier
