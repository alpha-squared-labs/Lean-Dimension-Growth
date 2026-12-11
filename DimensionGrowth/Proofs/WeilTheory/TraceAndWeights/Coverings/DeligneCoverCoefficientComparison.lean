/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneAbsoluteCompactDeck
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderTowerArithmeticRank
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactCoefficientNaturality

/-! Change coefficients on the compact direct image of functions on the
simultaneous cover. The comparison retains the action on coefficient values. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Ω A : Type} [Field Ω] [IsSepClosed Ω] [CommRing A] [Algebra Ω A]
    {k : Type} [Field k] [Fintype k] [Algebra k A] (r s : A)
    (C : CompactificationOf (Over.mk (Spec.algebraMap Ω A))) (n : ℕ)
local notation "f" => Spec.algebraMap Ω A
local notation "π" => Spec.algebraMap A (deckPairRing k r s)
local notation "X" => Spec (.of A)
local notation "Y" => Spec (.of (deckPairRing k r s))
local notation "up" R:arg => ModuleCat.uliftFunctor.{1,0} R
local notation "P" R:arg => locallyConstantCoefficient R (Y) ⋙ etaleModuleDirectImage.{0,0} R (π)
local notation "H" R:arg => DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} R (X)) 0 ⋙
  compactlySupportedCohomologyGroup.{0,0} Ω (f) C R (n : ℤ)
local notation "functions" R:arg => (up R) ⋙ (P R)
local notation "Φ" R:arg => (functions R) ⋙ (H R)

variable {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S)
local notation "res" => ModuleCat.restrictScalars.{1} ρ
local notation "res₀" => ModuleCat.restrictScalars.{0} ρ

/-- Restriction of a coefficient module changes only the scalars on a
locally constant function on the actual covering scheme. -/
def coverFunctionRestrictionIso :
    (functions S) ⋙ etaleModuleRestrictScalars ρ (X) ≅ (res₀) ⋙ (functions R) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

local notation "dSheaf" T:arg g:arg => Functor.whiskerLeft (up T) (coefficientFunctionDeckMap T r s g)
local notation "deck" T:arg g:arg => Functor.whiskerRight (dSheaf T g) (H T)

theorem coverFunctionRestrictionIso_deck (g : PhaseDeck k) :
    Functor.whiskerRight (dSheaf S g) (etaleModuleRestrictScalars ρ (X)) ≫ (coverFunctionRestrictionIso (k := k) r s ρ).hom =
      (coverFunctionRestrictionIso (k := k) r s ρ).hom ≫ Functor.whiskerLeft (res₀) (dSheaf R g) := by
  apply NatTrans.ext
  funext M
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  rfl

/-- Restriction passes through the direct image and absolute compact cohomology. -/
@[no_expose] def coverCompactValueRestrictionIso : (Φ S) ⋙ (res) ≅ (res₀) ⋙ (Φ R) :=
  CoefficientSquare.composeRestriction (p := functions R) (p' := functions S) (h := H R) (h' := H S)
    (coverFunctionRestrictionIso (k := k) r s ρ) (BettiPhaseGraph.geometricCompact_restrictScalars (f) C n ρ)

local notation "cmp" => coverCompactValueRestrictionIso (k := k) r s C n ρ

theorem coverCompactValueRestrictionIso_deck (g : PhaseDeck k) :
    Functor.whiskerRight (deck S g) (res) ≫ (cmp).hom =
      (cmp).hom ≫ Functor.whiskerLeft (res₀) (deck R g) :=
  CoefficientSquare.composeRestriction_map (p := functions R) (p' := functions S) (h := H R) (h' := H S)
    (coverFunctionRestrictionIso (k := k) r s ρ) (BettiPhaseGraph.geometricCompact_restrictScalars (f) C n ρ)
    (dSheaf R g) (dSheaf S g) (coverFunctionRestrictionIso_deck r s ρ g)

local notation "E₀" => ModuleCat.extendScalars.{0,0,0} ρ
local notation "E₁" => ModuleCat.extendScalars.{0,0,1} ρ
local notation "adj₀" => ModuleCat.extendRestrictScalarsAdj.{0,0,0} ρ
local notation "adj₁" => (show (E₁) ⊣ (res) from ModuleCat.extendRestrictScalarsAdj ρ)

/-- The canonical map from extending the compact group to taking compact
cohomology of the functions with extended coefficient values. -/
@[no_expose] def compactCoefficientExtension : (Φ R) ⋙ (E₁) ⟶ (E₀) ⋙ (Φ S) :=
  CoefficientSquare.extension (v := Φ R) (v' := Φ S) (adj₀) (adj₁) (cmp)

set_option maxRecDepth 3000 in
open scoped TensorProduct ChangeOfRings in
omit [Field k] [Algebra k A] in
theorem compactCoefficientExtension_one (M : ModuleCat.{0} R) (x : (Φ R).obj M) :
    ((cmp).app ((E₀).obj M)).hom ((compactCoefficientExtension (k := k) r s C n ρ).app M ((1 : S) ⊗ₜ[R,ρ] x)) =
      (Φ R).map ((adj₀).unit.app M) x :=
  by
    let t := (compactCoefficientExtension (k := k) r s C n ρ).app M
    let g := ((cmp).app ((E₀).obj M)).hom
    have eq : (adj₁).homEquiv _ _ t ≫ g = (Φ R).map ((adj₀).unit.app M) :=
      CoefficientSquare.extension_unit (v := Φ R) (v' := Φ S) (adj₀) (adj₁) (cmp) M
    exact (congrArg g (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply t x).symm).trans
      (ConcreteCategory.congr_hom eq x)

theorem compactCoefficientExtension_deck (g : PhaseDeck k) :
    Functor.whiskerRight (deck R g) (E₁) ≫ compactCoefficientExtension (k := k) r s C n ρ =
      compactCoefficientExtension (k := k) r s C n ρ ≫ Functor.whiskerLeft (E₀) (deck S g) :=
  CoefficientSquare.extension_map (v := Φ R) (v' := Φ S) (adj₀) (adj₁) (cmp)
    (deck R g) (deck S g) (coverCompactValueRestrictionIso_deck r s C n ρ g)

end DimensionGrowth.Deligne
