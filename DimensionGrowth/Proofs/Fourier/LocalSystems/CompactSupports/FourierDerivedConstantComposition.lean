/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierConstantPullbackComposition
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierPullbackSingleComposition
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierExactSingleComparison
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategorySingleCompIso
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.ConstantRingedLeftUnit

/-! The standard rank-one derived constant complex is pulled back from the
base equivariantly for the geometric action of every deck transformation. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.DerivedCategoryComparisons
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits comp_preservesFiniteLimits comp_preservesFiniteColimits
set_option maxHeartbeats 150000
set_option maxRecDepth 1024
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (Λ : Type) [CommRing Λ]
local notation "P" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "D" f:arg => etaleModuleDerivedInverseImage.{0,0} Λ f
local notation "η" F:arg => (Functor.mapDerivedCategorySingleFunctor F 0)
local notation "i" f:arg g:arg => etaleModuleInverseImageCompIso.{0,0} Λ f g
local notation "C" f:arg g:arg => etaleModuleDerivedInverseImageCompIsoUnconditional.{0,0} Λ f g
local notation "c" f:arg => etaleModuleInverseImageConstantIso.{0,0} Λ f
local notation "k" f:arg => etaleDerivedInverseImageSingleConstantIso.{0,0} Λ f
local notation "A" S:arg => Stacks.Cohomology.GlobalSections.constantModuleSheaf.{0} Λ (Scheme.smallEtaleTopology S)
local notation "s" S:arg => DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ S) 0
variable {X Y Z : Scheme.{0}}

local notation "cs" S:arg N:arg => (constantSheaf (Scheme.smallEtaleTopology S) (ModuleCat.{1} Λ)).obj N

/-- Composition on the underlying sheaf, expressed using the inverse comparison of exact pullbacks. -/
theorem phaseConstantPair (f : X ⟶ Y) (g : Y ⟶ Z) (N : ModuleCat.{1} Λ) :
    (P f).map ((c g).hom.app N) ≫ (c f).hom.app N =
      (i f g).inv.app (cs Z N) ≫ (c (f ≫ g)).hom.app N := by
  have h := phaseConstantPullback_comp Λ g f (f ≫ g) rfl N
  rw [phaseInverseImage_namedComposite Λ f g] at h
  exact h

/-- The composite on a constant sheaf in degree zero for any coefficient module. -/
theorem phaseDerivedConstantModule_raw (f : X ⟶ Y) (g : Y ⟶ Z) (N : ModuleCat.{1} Λ) :
    (D f).map ((η (P g)).hom.app (cs Z N) ≫ (s Y).map ((c g).hom.app N)) ≫
      (η (P f)).hom.app (cs Y N) ≫ (s X).map ((c f).hom.app N) =
      (C f g).inv.app ((s Z).obj (cs Z N)) ≫ (η (P (f ≫ g))).hom.app (cs Z N) ≫
        (s X).map ((c (f ≫ g)).hom.app N) :=
  phaseExactSingle_comparison (C₁ := EtaleModules.{0,0} Λ Z) (C₂ := EtaleModules.{0,0} Λ Y)
    (C₃ := EtaleModules.{0,0} Λ X) (P g) (P f) (P (f ≫ g)) (V := cs Z N) (W := cs Y N) (M := cs X N)
    ((c g).hom.app N) ((c f).hom.app N) ((c (f ≫ g)).hom.app N) ((i f g).inv.app (cs Z N))
    ((C f g).inv.app ((s Z).obj (cs Z N))) (phaseConstantPair Λ f g N) (phaseInversePair_single Λ f g (cs Z N))

/-- Expansion of the actual inverse image comparison at the rank-one constant complex. -/
theorem phaseDerivedConstant_hom (f : X ⟶ Y) :
    (k f).hom = (η (P f)).hom.app (A Y) ≫ (s X).map ((c f).hom.app (ModuleCat.of Λ (ULift.{1} Λ))) := by
  simp only [etaleDerivedInverseImageSingleConstantIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]

/-- Canonical inverse image of the standard constant complex commutes with composition. -/
theorem phaseDerivedConstant_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (D f).map (k g).hom ≫ (k f).hom = (C f g).inv.app ((s Z).obj (A Z)) ≫ (k (f ≫ g)).hom := by
  rw [phaseDerivedConstant_hom Λ g,phaseDerivedConstant_hom Λ f,phaseDerivedConstant_hom Λ (f ≫ g)]
  exact phaseDerivedConstantModule_raw Λ f g (ModuleCat.of Λ (ULift.{1} Λ))

private theorem changeMap {I : Type*} {C₀ : Type*} [Category* C₀] (F : I → C₀) {B : C₀}
    (u : ∀ j, F j ⟶ B) {a b : I} (eq : a = b) :
    eqToHom (congrArg F eq) ≫ u b = u a := by subst b; simp

/-- The canonical constant comparison is equivariant for the geometric deck descent. -/
theorem phaseDerivedConstant_deck (π : X ⟶ Y) (d : X ⟶ X) (hd : d ≫ π = π) :
    (deckPullbackAt Λ π d hd ((s Y).obj (A Y))).hom ≫ (k π).hom =
      (D d).map (k π).hom ≫ (k d).hom := by
  change ((C d π).inv.app _ ≫ eqToHom (congrArg (fun f : X ⟶ Y => (D f).obj ((s Y).obj (A Y))) hd)) ≫ _ = _
  rw [Category.assoc,changeMap (fun f : X ⟶ Y => (D f).obj ((s Y).obj (A Y))) (fun f => (k f).hom) hd]
  exact (phaseDerivedConstant_comp Λ d π).symm
end DimensionGrowth.Fourier
