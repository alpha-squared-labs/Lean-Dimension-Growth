/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneTensorDeckCoordinates
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactRealizationScalars
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneOrderPermutationTower

/-! Factor the signed arithmetic average on compact cohomology into the
positive translations and the quadratic half-difference. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EtaleLinearHom ArtinSchreierTwist EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] Sheaf.monoidalCategory

private theorem splitProductSum {K I : Type} [Field K] [Fintype I]
    {M : Type*} [AddCommGroup M] [Module K M] (w : I → K) (u : I → Module.End K M) (d : Module.End K M) :
    (∑ p : I × Bool, ((if p.2 then -1 else 1) * w p.1) •
      ((if p.2 then d else 1) * u p.1)) = (1-d) * ∑ i, w i • u i := by
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp [sub_eq_add_neg,add_mul,smul_add,add_comm]

variable {k A Ω : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] [Field Ω] [Algebra Ω A]
    (r s : A) (unit : IsUnit s) (two : IsUnit (2 : A)) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (C : TauCeti.Compactification (Spec.algebraMap Ω A)) (n : ℕ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Kχ" => ↥(characterCoefficientField ι ψ)
local notation "T" => positiveOrderQuotients ι ψ
local notation "X" => Spec (.of A)
local notation "et₁" => (finiteEtale_fibre k A r).1
local notation "et₂" => (KummerSign.cover_finiteEtale s unit two).1
local notation "U" => siteObject k r (et₁)
local notation "V" => permutationValueSheaf (Λ := (O)) (U)
local notation "L" => (T) ⋙ (V)
local notation "K" => KummerSign.permutationSheaf s (et₂) (O)
local notation "d" => (freeSections (O) (X) ⋙ presheafToSheaf (X).smallEtaleTopology (ModuleCat.{0} (O))).map
  (KummerSign.deck s (et₂))
local notation "q" => orderToCharacterField ι ψ
local notation "θ" => integralTraceCharacter ι ψ k
local notation "h" => orderCompactRealization ι ψ C n
local notation "aDeck" a:arg => permutationValueDeck (Λ := (O)) (U) (siteDeck k r (et₁) a)
local notation "Aop" a:arg => Functor.whiskerRight (Functor.whiskerLeft (T) (aDeck a)) (tensorRight (K))
local notation "Qop" => Functor.whiskerLeft (L) ((curriedTensor (ModSheaf (Spec (.of A)) ↥(characterOrder ι ψ))).flip.map (d))
local notation "z" g:arg => Functor.whiskerLeft (T) (coordinateTensorDeck r s unit two (O) g)
local notation "pair" a:arg b:arg => (phaseDeckCoordinates k).symm (a,b)
local notation "B" => (h).obj ((L) ⋙ tensorRight (K))

private theorem deckFactor (a : k) (b : Bool) :
    (h).map (z (pair a b)) = (h).map (Aop a) ≫ (if b then (h).map (Qop) else 𝟙 (B)) := by
  have coord := coordinateTensorDeck_coordinates r s unit two (O) a b
  cases b
  · rw [ite_eq_right (by decide : ¬ false = true),Category.comp_id]
    apply (h).congr_map
    rw [coord]
    apply NatTrans.ext
    funext j
    exact tensorHom_id _ _
  · rw [ite_eq_left rfl,← (h).map_comp]
    apply (h).congr_map
    rw [coord]
    apply NatTrans.ext
    funext j
    exact tensorHom_def _ _

/-- Write the arithmetic average using the compact realization of the
positive tensor diagram. -/
def tensorRealizationAverage : Module.End (Kχ) (B) :=
  (Fintype.card (PhaseDeck k) : Kχ)⁻¹ • ∑ g : PhaseDeck k, signedCharacterValue ι ψ g • ((h).map (z g)).hom

def tensorCompactTranslation (a : k) : Module.End (Kχ) (B) := ((h).map (Aop a)).hom

def tensorCompactInvolution : Module.End (Kχ) (B) := ((h).map (Qop)).hom

/-- Exact factorization of the normalized arithmetic endomorphism on the
compact group of the two geometric permutation factors. -/
theorem orderTensorProjector_factors :
    tensorRealizationAverage r s unit two ι ψ C n =
      (Fintype.card (PhaseDeck k) : Kχ)⁻¹ •
        ((1 - tensorCompactInvolution r s unit two ι ψ C n) * ∑ a : k, (q) (θ a) • tensorCompactTranslation r s unit two ι ψ C n a) := by
  let u (a : k) : Module.End (Kχ) (B) := ((h).map (Aop a)).hom
  let d₀ : Module.End (Kχ) (B) := ((h).map (Qop)).hom
  let w (a : k) := (q) (θ a)
  let z₀ (g : PhaseDeck k) : Module.End (Kχ) (B) := ((h).map (z g)).hom
  change (Fintype.card (PhaseDeck k) : Kχ)⁻¹ • ∑ g : PhaseDeck k, signedCharacterValue ι ψ g • z₀ g = _
  apply congrArg
  rw [← (phaseDeckCoordinates k).symm.sum_comp]
  apply Eq.trans _ (splitProductSum w u d₀)
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ _
  rw [signedCharacterValue_coordinates]
  apply congrArg
  have f := congrArg ModuleCat.Hom.hom (deckFactor r s unit two ι ψ C n a b)
  cases b <;> exact f

theorem tensorRealizationAverage_eq :
    tensorRealizationAverage r s unit two ι ψ C n =
      orderTensorProjector r s unit two ι ψ (EndpointOrthogonality.stacksCompactification C) n := rfl

end DimensionGrowth.Deligne
