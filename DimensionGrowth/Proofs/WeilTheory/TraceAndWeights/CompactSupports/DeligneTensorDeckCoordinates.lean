/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneTensorCompactProjector
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneIntegralTranslationAverage

/-! The positive additive translation and the two quadratic actions in
the signed arithmetic character average. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace DimensionGrowth.Deligne
open BettiPhaseGraph ArtinSchreierTwist EtaleCompactSections EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] Sheaf.monoidalCategory
variable {k : Type} [Field k] [Fintype k]
local notation "pair" z:arg j:arg => (phaseDeckCoordinates k).symm (z,j)

theorem signedCharacterValue_coordinates (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (a : k) (b : Bool) :
    signedCharacterValue ι ψ (pair a b) =
      (if b then -1 else 1) * orderToCharacterField ι ψ (integralTraceCharacter ι ψ k a) := by
  unfold signedCharacterValue
  apply congrArg₂ (· * ·)
  · rw [Equiv.apply_symm_apply]
  · apply Subtype.ext
    change twoAdicLift ι ψ ((phaseDeckCoordinates k) (pair a b)).1 = ((integralTraceCharacter ι ψ k a : ↥(characterOrder ι ψ)) : Coeff)
    rw [Equiv.apply_symm_apply]
    simpa using (integralTraceCharacter_value ι ψ k a).symm

variable {A : Type} [CommRing A] [Nontrivial A] [Algebra k A] (r s : A)
    (unit : IsUnit s) (two : IsUnit (2 : A)) (R : Type) [CommRing R]
local notation "X" => Spec (.of A)
local notation "et₁" => (finiteEtale_fibre k A r).1
local notation "et₂" => (KummerSign.cover_finiteEtale s unit two).1
local notation "U" => siteObject k r (et₁)
local notation "P" => freeSections R (X) ⋙ presheafToSheaf (X).smallEtaleTopology (ModuleCat.{0} R)
local notation "K" => KummerSign.permutationSheaf s (et₂) R
local notation "z" => (P).map (KummerSign.deck s (et₂))
local notation "aDeck" a:arg => permutationValueDeck (Λ := R) (U) (siteDeck k r (et₁) a)
local notation "β" b:arg => (if b then (z) else 𝟙 (K))

theorem coordinateTensorDeck_coordinates (a : k) (b : Bool) :
    coordinateTensorDeck r s unit two R (pair a b) = tensorDeckMap (aDeck a) (β b) := by
  have additive : -((pair a b)⁻¹ : PhaseDeck k).1.toAdd = a := neg_neg _
  have quad (b : Bool) : finTwoEquiv ((pair a b)⁻¹ : PhaseDeck k).2.toAdd = b := by
    change finTwoEquiv (-finTwoEquiv.symm b) = b
    cases b <;> decide
  let g := pair a b
  let base (v : KummerSign.Cover s →ₐ[A] KummerSign.Cover s) := AffineEtaleStalk.siteMap (et₂) (et₂) v
  have quadId : base (AlgHom.id A (KummerSign.Cover s)) = 𝟙 _ := by
    apply MorphismProperty.Over.Hom.ext
    exact Spec.map_id _
  change tensorDeckMap (aDeck (-g⁻¹.1.toAdd)) ((P).map (base (productDeck_quadratic (s := s) g⁻¹))) = _
  rw [additive]
  apply congrArg
  change (P).map (base (if finTwoEquiv g⁻¹.2.toAdd then _ else _)) = _
  rw [quad]
  cases b
  · exact ((P).congr_map quadId).trans ((P).map_id _)
  · rfl

end DimensionGrowth.Deligne
