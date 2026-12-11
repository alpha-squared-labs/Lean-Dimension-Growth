/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneOpenTwistConjugation
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactTwistLinearMap
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneDeckFrobeniusDescent

/-! The translated Frobenius on compact cohomology of the actual
arithmetic coefficient sheaves, with a comparison linear over the original coefficient ring. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Frobenius Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable (Λ : Type) [CommRing Λ] {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E]
  [Algebra k E] (j : E →ₐ[k] Alg k) (t : PhaseDeck k) (D : DeckTwistCoordinates j (phaseDeckCoordinates k t))
  {R : Type} [CommRing R] [Algebra E R] [Algebra k R] [IsScalarTower k E R] (r s : R)
  [Algebra E (Alg k)] [IsScalarTower k E (Alg k)] (hj : ∀ z : E, algebraMap E (Alg k) z = j z)
  (J : CompactificationOf (Over.mk (Spec.algebraMap E R)))
  (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e)
local notation "Ω" => Alg k
local notation "U" => deckPairRing k r s
local notation "W" => affineDeckTwistRing j (phaseDeckCoordinates k t) D r s
local notation "f₀" => Spec.algebraMap E R
local notation "obj" A:arg => Over.mk (Spec.algebraMap E A)
local notation "i" A:arg => arithmeticCoverProjection E A R
local notation "j₀" => (Over.homMk J.immersion J.immersion_toBase : (obj R) ⟶ Over.mk J.toBase)
local instance : IsOpenImmersion (j₀).left := inferInstanceAs (IsOpenImmersion J.immersion)
local notation "pf" m:arg => etaleModuleDirectImage.{0,0} Λ m
local notation "pb" m:arg => etaleModuleInverseImage.{0,0} Λ m
local notation "ex" => etaleModuleExtensionByZero.{0,0} Λ J.immersion
local notation "P" => pb (fieldBaseChangeProj (Over.mk J.toBase) Ω)
local notation "P₀" => pb (fieldBaseChangeProj (obj R) Ω)
local notation "sh" A:arg => locallyConstantCoefficient Λ (obj A).left ⋙ (pf (i A).left)
local notation "cmp" => arithmeticPermutationTwistIso Λ j t D r s hj
local notation "H" n:arg => compactSupportSheafCohomology Λ (f₀) J Ω n
local notation "φ" n:arg => compactSupportSheafFrobenius Λ (f₀) J Ω p e card n
local notation "τ" => frobeniusBaseChangeTwist.{0,0} Λ (Over.mk J.toBase) Ω p e card
local notation "F₀" => geometricFrobeniusBaseChange (Over.mk J.toBase) Ω p e card

/-- The extension of the inverse geometric comparison to the arithmetic
compactification. The inverse direction sends the twist to the original. -/
def arithmeticTwistExtendedIso (M : ModuleCat.{1} Λ) :
    (P).obj ((ex).obj ((sh W).obj M)) ≅ (P).obj ((ex).obj ((sh U).obj M)) :=
  geometricOpenExtensionIso Λ (j₀) Ω ((cmp).app M).symm

local notation "v" M:arg => arithmeticTwistExtendedIso Λ j t D r s hj J M
local notation "deck" M:arg => (arithmeticDeckSheafAction r s Λ M t).asHom

theorem arithmeticTwistExtendedIso_frobenius (M : ModuleCat.{1} Λ) :
    (τ).app ((ex).obj ((sh W).obj M)) ≫ (pf (F₀)).map (v M).hom =
      (v M).hom ≫ (τ).app ((ex).obj ((sh U).obj M)) ≫ (pf (F₀)).map ((P).map ((ex).map (deck M))) :=
  geometricOpenInverse_frobenius Λ (j₀) Ω p e card ((cmp).app M) (deck M)
    (arithmeticDeck_frobeniusDescent Λ j t D r s hj p e card M)

def arithmeticTwistCompactLinearIso (n : ℤ) (M : ModuleCat.{1} Λ) :
    (H n).obj ((sh W).obj M) ≅ (H n).obj ((sh U).obj M) :=
  geometricCompactIso Λ (f₀) J Ω (v M) n

theorem arithmeticTwistCompactLinearIso_frobenius (n : ℕ) (M : ModuleCat.{1} Λ) :
    (φ n).app ((sh W).obj M) ≫ (arithmeticTwistCompactLinearIso Λ j t D r s hj J n M).hom =
      (arithmeticTwistCompactLinearIso Λ j t D r s hj J n M).hom ≫ (φ n).app ((sh U).obj M) ≫ (H n).map (deck M) :=
  geometricCompactMap_frobenius Λ (f₀) J Ω p e card (v M).hom (deck M)
    (arithmeticTwistExtendedIso_frobenius Λ j t D r s hj J p e card M) n

omit [Algebra k R] [IsScalarTower k E R] [IsScalarTower k E (Alg k)] in
theorem arithmeticTwistExtendedIso_naturality {M N : ModuleCat.{1} Λ} (w : M ⟶ N) :
    (P).map ((ex).map ((sh W).map w)) ≫ (v N).hom =
      (v M).hom ≫ (P).map ((ex).map ((sh U).map w)) := by
  have h := (cmp).inv.naturality w
  change (P₀).map ((sh W).map w) ≫ ((cmp).app N).inv = ((cmp).app M).inv ≫ (P₀).map ((sh U).map w) at h
  have a := congrArg (geometricOpenExtensionMap Λ (j₀) Ω) h
  rw [geometricOpenExtensionMap_comp,geometricOpenExtensionMap_comp,
    geometricOpenExtensionMap_arithmetic,geometricOpenExtensionMap_arithmetic] at a
  exact a

/-- The specified geometric compact comparisons are natural in all
coefficient morphisms, including the reduction maps of an adic tower. -/
def arithmeticTwistCompactNaturalIso (n : ℤ) : (sh W) ⋙ (H n) ≅ (sh U) ⋙ (H n) :=
  NatIso.ofComponents (arithmeticTwistCompactLinearIso Λ j t D r s hj J n) (by
    intro M N w
    have h := arithmeticTwistExtendedIso_naturality Λ j t D r s hj J w
    have a := congrArg (fun f ↦ geometricCompactMap Λ (f₀) J Ω f n) h
    rw [geometricCompactMap_comp,geometricCompactMap_comp,
      geometricCompactMap_arithmetic,geometricCompactMap_arithmetic] at a
    exact a)

end DimensionGrowth.Deligne
