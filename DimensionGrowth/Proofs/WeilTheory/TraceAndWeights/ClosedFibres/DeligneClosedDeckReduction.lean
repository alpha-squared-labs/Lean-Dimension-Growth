/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedGeometricChart

/-! The two-root cover and its coefficient functions pull back along a chart
map with the prescribed phase and unit. Translation and sign act through
the same comparison, also when the chart map is a reduction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open EllipticHalving ClosedFibrePresentation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k R S : Type} [Field k] [Fintype k] [CommRing R] [CommRing S]
    (f : R →+* S) (r s : R) (u v : S) (hr : f r = u) (hs : f s = v)

def deckPairMap : deckPairRing k r s →+* deckPairRing k u v :=
  letI := f.toAlgebra
  baseChartRingMap (deckPairBaseChangeOfMap (k := k) f r s u v hr hs)

local notation "h" => deckPairMap (k := k) f r s u v hr hs

omit [Field k] in
theorem deckPairMap_coordinates :
    (∀ b : R, (h) (algebraMap R (deckPairRing k r s) b) =
      algebraMap S (deckPairRing k u v) (f b)) ∧
    (h) (DeckPair.additive k r s) = DeckPair.additive k u v ∧
    (h) (DeckPair.square k r s) = DeckPair.square k u v := by
  subst u v
  let := f.toAlgebra
  change (∀ b : R, baseChartRingMap (deckPairBaseChange k S r s) _ = _) ∧ _
  refine ⟨fun b ↦ baseChartRingMap_algebraMap (deckPairBaseChange k S r s) b, ?_, ?_⟩
  · change baseChartRingMap (deckPairBaseChange k S r s) (DeckPair.additive k r s) = _
    simp [DeckPair.additive, deckPairBaseChange]
    rfl
  · change baseChartRingMap (deckPairBaseChange k S r s) (DeckPair.square k r s) = _
    simp [DeckPair.square, deckPairBaseChange]
    rfl

variable [Algebra k R] [Algebra k S] (scalars : ∀ a : k, f (algebraMap k R a) = algebraMap k S a)

include scalars in
theorem deckPairMap_action (g : PhaseDeck k) :
    (arithmeticDeckOperator u v g).toRingHom.comp (h) = (h).comp (arithmeticDeckOperator r s g).toRingHom := by
  let D := arithmeticDeckOperator r s g
  let D' := arithmeticDeckOperator u v g
  obtain ⟨coeff,add,sq⟩ := deckPairMap_coordinates (k := k) f r s u v hr hs
  have c (b : R) : D' ((h) (algebraMap R (deckPairRing k r s) b)) =
      (h) (D (algebraMap R (deckPairRing k r s) b)) := by rw [D.commutes,coeff,D'.commutes]
  apply AdjoinRoot.ringHom_ext
  · apply AdjoinRoot.ringHom_ext
    · exact RingHom.ext c
    · change D' ((h) (DeckPair.additive k r s)) = (h) (D (DeckPair.additive k r s))
      rw [add,arithmeticDeckOperator_additive,arithmeticDeckOperator_additive,map_sub,add,coeff,scalars]
  · change D' ((h) (DeckPair.square k r s)) = (h) (D (DeckPair.square k r s))
    rw [sq,arithmeticDeckOperator_square,arithmeticDeckOperator_square,map_mul,sq,coeff]
    cases sign : finTwoEquiv g.2.toAdd <;> simp [arithmeticSign,sign]

local notation "π₀" => Spec.algebraMap R (deckPairRing k r s)
local notation "π₁" => Spec.algebraMap S (deckPairRing k u v)
local notation "a" => Spec.map (CommRingCat.ofHom f)
local notation "b" => Spec.map (CommRingCat.ofHom (h))

omit [Field k] [Algebra k R] [Algebra k S] in
theorem deckPairMap_pullback : IsPullback (π₁) (b) (a) (π₀) := by
  let := f.toAlgebra
  exact (AffineEtaleStalk.etaleChartBasePullback (deckPairBaseChangeOfMap (k := k) f r s u v hr hs)).flip

local instance : IsIntegralHom (π₀) := by
  have : IsFinite (π₀) := (IsFinite.SpecMap_iff _).mpr
    (RingHom.finite_algebraMap.mpr (deckPairRing_finite k r s))
  infer_instance

variable (Λ : Type) [CommRing Λ]
local notation "D" A:arg x:arg y:arg => locallyConstantCoefficient Λ (Spec (.of (deckPairRing k x y))) ⋙
  etaleModuleDirectImage.{0,0} Λ (Spec.algebraMap A (deckPairRing k x y))

/-- Base change for the entire coefficient functor on the simultaneous cover. -/
def deckPairMap_permutation :
    (D R r s) ⋙ etaleModuleInverseImage.{0,0} Λ (a) ≅ (D S u v) :=
  coverFunctionsBaseChange Λ (π₀) (π₁) (a) (b) (deckPairMap_pullback f r s u v hr hs)

local notation "c" => deckPairMap_permutation (k := k) f r s u v hr hs Λ

include scalars in
theorem deckPairMap_permutation_action (M : ModuleCat.{1} Λ) (g : PhaseDeck k) :
    ((c).app M).hom ≫ (arithmeticDeckSheafAction u v Λ M g).asHom =
      (etaleModuleInverseImage.{0,0} Λ (a)).map (arithmeticDeckSheafAction r s Λ M g).asHom ≫ ((c).app M).hom := by
  apply coverFunctionsBaseChange_deck
  rw [← Spec.map_comp,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (deckPairMap_action f r s u v hr hs scalars g))

end DimensionGrowth.Deligne
