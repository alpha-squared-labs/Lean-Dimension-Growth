/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DelignePermutationFrobeniusComparison
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! The root translations intertwine the canonical Frobenius of the two
arithmetic direct images on the geometric base, at every coefficient. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Frobenius Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

private theorem fieldBaseChangeEnd_over {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
    {U Y : Over (Spec (.of E))} (f : U ⟶ Y) (t : U ⟶ U) (h : t.left ≫ f.left = f.left) :
    fieldBaseChangeMap t Ω ≫ fieldBaseChangeMap f Ω = fieldBaseChangeMap f Ω := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ fieldBaseChangeProj Y Ω = _
    rw [Category.assoc,fieldBaseChangeMap_comp_fst,← Category.assoc,fieldBaseChangeMap_comp_fst,
      Category.assoc,h]
  · rw [Category.assoc,fieldBaseChangeMap_comp_snd,fieldBaseChangeMap_comp_snd]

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

omit [Fintype E] [Algebra k E] [Algebra k R] [IsScalarTower k E R] [Algebra E (Alg k)] [IsScalarTower k E (Alg k)] in
private theorem finiteProjection (r' s' : R) : IsFinite (arithmeticCoverProjection E (deckPairRing k r' s') R).left :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr (deckPairRing_finite k r' s'))

local instance : IsIntegralHom (arithmeticCoverProjection E (deckPairRing k r s) R).left := by
  have := finiteProjection (k := k) (E := E) r s
  exact inferInstanceAs (IsIntegralHom (arithmeticCoverProjection E (deckPairRing k r s) R).left)

local instance : IsIntegralHom (arithmeticCoverProjection E (affineDeckTwistRing j (phaseDeckCoordinates k t) D r s) R).left := by
  have := finiteProjection (k := k) (E := E) (r - algebraMap E R D.offset) (algebraMap E R D.scale⁻¹ * s)
  exact inferInstanceAs (IsIntegralHom (arithmeticCoverProjection E (deckPairRing k (r - algebraMap E R D.offset) (algebraMap E R D.scale⁻¹ * s)) R).left)

omit [Fintype E] [Algebra k E] [IsScalarTower k E R] [IsScalarTower k E (Alg k)] in
theorem fieldBaseChangeDeck_over : (δ) ≫ (π U) = (π U) :=
  fieldBaseChangeEnd_over (i U) (end₀) (arithmeticDeck_over r s t)

def arithmeticPermutationTwistIso := permutationBaseChangeIso Λ (i U) (i W) Ω (c) (hc)

local notation "cmp" => arithmeticPermutationTwistIso Λ j t D r s hj
local notation "pf" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "F" => geometricFrobeniusBaseChange (obj R) Ω p e card
local notation "η" A:arg M:arg => (frobeniusBaseChangeTwist.{0,0} Λ (obj R) Ω p e card).app
  ((pf (i A).left).obj ((locallyConstantCoefficient Λ _).obj M))

theorem arithmeticPermutationTwistIso_frobenius (M : ModuleCat.{1} Λ) :
    ((cmp).app M).hom ≫ (η W M) =
      (((b U).app M).hom ≫ (coverFunctionMap Λ (π U) (π U) (δ) (fieldBaseChangeDeck_over (E := E) t r s)).app M ≫
        ((b U).app M).inv) ≫ (η U M) ≫ (pf (F)).map ((cmp).app M).hom :=
  permutationBaseChangeIso_frobenius Λ (i U) (i W) Ω p e card (c) (hc) (δ)
    (fieldBaseChangeDeck_over (E := E) t r s) (fieldBaseChangeTwistComparison_arithmeticDeck j r s hj p e card t D) M

end DimensionGrowth.Deligne
