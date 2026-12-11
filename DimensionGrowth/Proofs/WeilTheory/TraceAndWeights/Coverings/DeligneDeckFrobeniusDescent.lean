/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneCoverDeckBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! The correction in the canonical Frobenius square is the pullback of the
original arithmetic deck operator, naturally in the coefficient module. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Frobenius Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable (Λ : Type) [CommRing Λ] {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E]
  [Algebra k E] (j : E →ₐ[k] Alg k) (t : PhaseDeck k) (D : DeckTwistCoordinates j (phaseDeckCoordinates k t))
  {R : Type} [CommRing R] [Algebra E R] [Algebra k R] [IsScalarTower k E R] (r s : R)
  [Algebra E (Alg k)] [IsScalarTower k E (Alg k)] (hj : ∀ z : E, algebraMap E (Alg k) z = j z)
  (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e)
local notation "Ω" => Alg k
local notation "g" => phaseDeckCoordinates k t
local notation "U" => deckPairRing k r s
local notation "W" => affineDeckTwistRing j (g) D r s
local notation "obj" A:arg => Over.mk (Spec.algebraMap E A)
local notation "i" A:arg => arithmeticCoverProjection E A R
local notation "π" A:arg => fieldBaseChangeMap (i A) Ω
local notation "c" => fieldBaseChangeTwistComparison j (g) D r s hj
local notation "hc" => fieldBaseChangeTwistComparison_over j (g) D r s hj
local notation "end₀" => arithmeticAffineEnd E (U) ((arithmeticDeckAction r s t).restrictScalars E)
local notation "δ" => fieldBaseChangeMap (end₀) Ω
local notation "b" A:arg => coverFunctionsBaseChange Λ (i A).left (π A) (fieldBaseChangeProj (obj R) Ω)
  (fieldBaseChangeProj (obj A) Ω) (isPullback_fieldBaseChangeMap (i A) Ω)

local notation "cmp" => arithmeticPermutationTwistIso Λ j t D r s hj
local notation "pf" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "F" => geometricFrobeniusBaseChange (obj R) Ω p e card
local notation "η" A:arg M:arg => (frobeniusBaseChangeTwist.{0,0} Λ (obj R) Ω p e card).app
  ((pf (i A).left).obj ((locallyConstantCoefficient Λ _).obj M))


local notation "pb" f:arg => etaleModuleInverseImage.{0,0} Λ f
/-- The same arithmetic deck morphism used to act on the rational tower
is the correction at each coefficient module in the descent square. -/
theorem arithmeticDeck_frobeniusDescent (M : ModuleCat.{1} Λ) :
    ((cmp).app M).hom ≫ (η W M) =
      (pb (fieldBaseChangeProj (obj R) Ω)).map ((arithmeticDeckSheafAction r s Λ M t).asHom) ≫
        (η U M) ≫ (pf (F)).map ((cmp).app M).hom := by
  have fin : IsFinite (i U).left :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr (deckPairRing_finite k r s))
  have hd := coverFunctionsBaseChange_deck Λ M (end₀).left (δ) (fieldBaseChangeProj (obj U) Ω)
    (fieldBaseChangeMap_comp_fst (end₀) Ω) (i U).left (π U) (fieldBaseChangeProj (obj R) Ω)
    (isPullback_fieldBaseChangeMap (i U) Ω) (arithmeticDeck_over r s t) (fieldBaseChangeDeck_over (E := E) t r s)
  let β := (b U).app M
  let d := (coverFunctionMap Λ (π U) (π U) (δ) (fieldBaseChangeDeck_over (E := E) t r s)).app M
  let v := (pb (fieldBaseChangeProj (obj R) Ω)).map ((arithmeticDeckSheafAction r s Λ M t).asHom)
  change β.hom ≫ d = v ≫ β.hom at hd
  have h : β.hom ≫ d ≫ β.inv = v := by
    rw [← Category.assoc,hd,Category.assoc,β.hom_inv_id]
    exact Category.comp_id v
  exact (arithmeticPermutationTwistIso_frobenius Λ j t D r s hj p e card M).trans
    (congrArg (· ≫ (η U M) ≫ (pf (F)).map ((cmp).app M).hom) h)

end DimensionGrowth.Deligne
