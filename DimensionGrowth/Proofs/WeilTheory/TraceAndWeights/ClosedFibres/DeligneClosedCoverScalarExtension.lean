/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneParameterFieldPresentation
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneCoverDeckBaseChange
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPolynomialSaturation

/-! Scalar extension of a polynomial chart together with its additive and
quadratic root cover. Both root coordinates and every deck map are preserved. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open EllipticHalving Stacks.EtaleCohomology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

section Chart
variable {k F E R S : Type} [Field k] [Fintype k] [Field F] [Field E] [Algebra F E]
    [CommRing R] [Algebra F R] [CommRing S] [Algebra E S]
    (e : E ⊗[F] R ≃ₐ[E] S) (r s : R) (u v : S)
    (hr : baseChartRingMap e r = u) (hs : baseChartRingMap e s = v)
local notation "P" x:arg => ArtinSchreierTwist.equation k x
local notation "Q" a:arg b:arg => KummerSign.equation (AdjoinRoot.of (P a) b)

def additiveChartExtension : E ⊗[F] AdjoinRoot (P r) ≃ₐ[E] AdjoinRoot (P u) :=
  adjoinChartEquiv e (P r) (P u) (by simp [ArtinSchreierTwist.equation,hr])

local notation "a₀" => additiveChartExtension (k := k) e r u hr

def deckChartExtension : E ⊗[F] deckPairRing k r s ≃ₐ[E] deckPairRing k u v :=
  adjoinChartEquiv (a₀) (Q r s) (Q u v) (by
    simp [KummerSign.equation,additiveChartExtension,hs])

local notation "c" => deckChartExtension (k := k) e r s u v hr hs
local notation "h" => baseChartRingMap (c)

omit [Field k] in
theorem deckChartExtension_coefficient (b : R) :
    (h) (algebraMap R (deckPairRing k r s) b) =
      algebraMap S (deckPairRing k u v) (baseChartRingMap e b) := by
  change (h) (AdjoinRoot.of (Q r s) (AdjoinRoot.of (P r) b)) = _
  simp only [deckChartExtension,additiveChartExtension,adjoinChartEquiv_of]
  rfl

omit [Field k] in
theorem deckChartExtension_additive :
    (h) (DeckPair.additive k r s) = DeckPair.additive k u v := by
  simp [DeckPair.additive,deckChartExtension,additiveChartExtension]

omit [Field k] in
theorem deckChartExtension_square :
    (h) (DeckPair.square k r s) = DeckPair.square k u v := adjoinChartEquiv_root ..

variable [Algebra k R] [Algebra k S] (scalars : ∀ a : k, baseChartRingMap e (algebraMap k R a) = algebraMap k S a)

include scalars in
theorem deckChartExtension_action (g : PhaseDeck k) :
    (arithmeticDeckOperator u v g).toRingHom.comp (h) =
      (h).comp (arithmeticDeckOperator r s g).toRingHom := by
  let D := arithmeticDeckOperator r s g
  let D' := arithmeticDeckOperator u v g
  have coeff (b : R) := deckChartExtension_coefficient (k := k) e r s u v hr hs b
  have add := deckChartExtension_additive (k := k) e r s u v hr hs
  have sq := deckChartExtension_square (k := k) e r s u v hr hs
  have ca (b : R) : D' ((h) (algebraMap R (deckPairRing k r s) b)) =
      (h) (D (algebraMap R (deckPairRing k r s) b)) := by rw [D.commutes,coeff,D'.commutes]
  have xa : D' ((h) (DeckPair.additive k r s)) = (h) (D (DeckPair.additive k r s)) := by
    rw [add,arithmeticDeckOperator_additive,arithmeticDeckOperator_additive,map_sub,add,coeff,scalars]
  have ya : D' ((h) (DeckPair.square k r s)) = (h) (D (DeckPair.square k r s)) := by
    rw [sq,arithmeticDeckOperator_square,arithmeticDeckOperator_square,map_mul,sq,coeff]
    cases sign : finTwoEquiv g.2.toAdd <;> simp [arithmeticSign,sign]
  apply AdjoinRoot.ringHom_ext
  · apply AdjoinRoot.ringHom_ext
    · exact RingHom.ext ca
    · exact xa
  · exact ya

local notation "U" => deckPairRing k r s
local notation "V" => deckPairRing k u v
local notation "π" => Spec.algebraMap R (U)
local notation "π'" => Spec.algebraMap S (V)
local notation "b" => Spec.map (CommRingCat.ofHom (baseChartRingMap e))
local notation "f" => Spec.map (CommRingCat.ofHom (h))

private theorem spec_tower (L B T : Type) [CommRing L] [CommRing B] [CommRing T]
    [Algebra L B] [Algebra B T] [Algebra L T] [IsScalarTower L B T] :
    Spec.algebraMap B T ≫ Spec.algebraMap L B = Spec.algebraMap L T := by
  unfold Spec.algebraMap
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq L B T).symm)

omit [Algebra k R] [Algebra k S] [Field k] in
/-- The map of simultaneous covers is cartesian over the map of charts. -/
theorem deckChartExtension_pullback : IsPullback (π') (f) (b) (π) := by
  apply IsPullback.flip
  apply IsPullback.of_bot (h₃₁ := Spec.algebraMap F E)
    (v₂₁ := Spec.algebraMap E S) (v₂₂ := Spec.algebraMap F R)
  · rw [spec_tower,spec_tower]
    exact AffineEtaleStalk.etaleChartBasePullback (c)
  · unfold Spec.algebraMap
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext (deckChartExtension_coefficient e r s u v hr hs)))
  · exact AffineEtaleStalk.etaleChartBasePullback e

local instance : IsIntegralHom (π) := by
  have : IsFinite (π) := (IsFinite.SpecMap_iff _).mpr
    (RingHom.finite_algebraMap.mpr (deckPairRing_finite k r s))
  infer_instance

local notation "cmp" Λ:arg => coverFunctionsBaseChange Λ (π) (π') (b) (f)
  (deckChartExtension_pullback (k := k) e r s u v hr hs)
local notation "δ" a:arg d:arg g:arg => Spec.map (CommRingCat.ofHom (arithmeticDeckOperator a d g).toRingHom)
local notation "d₀" Λ:arg g:arg => coverFunctionMap Λ (π) (π) (δ r s g) (arithmeticDeck_over r s g)
local notation "d₁" Λ:arg g:arg => coverFunctionMap Λ (π') (π') (δ u v g) (arithmeticDeck_over u v g)

include scalars in
/-- The finite-coefficient permutation sheaf on the larger chart is the
pullback of the one on the smaller chart, equivariantly for every translation. -/
theorem deckChartExtension_permutation (Λ : Type) [CommRing Λ] (M : ModuleCat.{1} Λ) (g : PhaseDeck k) :
    ((cmp Λ).app M).hom ≫ (d₁ Λ g).app M =
      (Stacks.EtaleCohomology.etaleModuleInverseImage.{0,0} Λ (b)).map ((d₀ Λ g).app M) ≫
        ((cmp Λ).app M).hom := by
  apply coverFunctionsBaseChange_deck
  rw [← Spec.map_comp,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (deckChartExtension_action e r s u v hr hs scalars g))

end Chart

section Polynomial
variable {k F E : Type} [Field k] [Fintype k] [Field F] [Field E] [Algebra F E] {n : ℕ}
    (I : Ideal (Poly F n)) (P Q : Poly F n)
local notation "φ" => MvPolynomial.map (σ := Fin n) (algebraMap F E)
local notation "π₀" => Ideal.Quotient.mk I
local notation "π₁" => Ideal.Quotient.mk (I.map (φ))
local notation "R₀" => Poly F n ⧸ I
local notation "R₁" => Poly E n ⧸ I.map (φ)

/-- The coordinate-ring comparison also identifies the polynomial classes of the two functions. -/
@[no_expose] def polynomialChartScalarExtension : E ⊗[F] (R₀) ≃ₐ[E] (R₁) :=
  BettiPhaseGraph.polyQuotientFibre I E

local notation "e₀" => polynomialChartScalarExtension (E := E) I
theorem polynomialChartScalarExtension_class (p : Poly F n) :
    baseChartRingMap (e₀) ((π₀) p) = (π₁) ((φ) p) :=
  BettiPhaseGraph.polyQuotientFibre_class I E p

/-- Extension of constants preserves the simultaneous cover, including the scheme structure
of an arbitrary polynomial presentation. -/
def polynomialCoverScalarExtension :
    E ⊗[F] deckPairRing k ((π₀) P) ((π₀) Q) ≃ₐ[E]
      deckPairRing k ((π₁) ((φ) P)) ((π₁) ((φ) Q)) :=
  deckChartExtension (e₀) _ _ _ _ (polynomialChartScalarExtension_class I P)
    (polynomialChartScalarExtension_class I Q)

/-- The map of arithmetic coordinate rings induced by extension of constants. -/
def polynomialCoverExtensionMap :=
  baseChartRingMap (polynomialCoverScalarExtension (k := k) (E := E) I P Q)

variable [Algebra k F] [Algebra k E] [IsScalarTower k F E]
local notation "D₀" g:arg => arithmeticDeckOperator ((π₀) P) ((π₀) Q) g
local notation "D₁" g:arg => arithmeticDeckOperator ((π₁) ((φ) P)) ((π₁) ((φ) Q)) g

theorem polynomialCoverScalarExtension_action (g : PhaseDeck k) :
    let h := baseChartRingMap (polynomialCoverScalarExtension (k := k) (E := E) I P Q)
    (D₁ g).toRingHom.comp h = h.comp (D₀ g).toRingHom := by
  apply deckChartExtension_action
  intro a
  rw [IsScalarTower.algebraMap_apply k F (R₀),baseChartRingMap_algebraMap,
    ← IsScalarTower.algebraMap_apply k F E, ← IsScalarTower.algebraMap_apply k E (R₁)]

end Polynomial

/-- The equivariant comparison for the presentation used by the arithmetic Frobenius
operators at the original geometric parameter. -/
def ClosedFibrePresentation.residueCoverExtension {k E : Type} [Field k] [Fintype k]
    [Field E] [Fintype E] [Algebra k E] (j : E →ₐ[k] Alg k) {m n : ℕ} (z : Vec E m) (A : Phase k m n)
    (C : ClosedFibrePresentation (parameterResidueField (extendVec j.toRingHom z)).val A
      (residueParameter (extendVec j.toRingHom z))) :=
  letI := (parameterFieldEmbedding j z).toRingHom.toAlgebra
  polynomialCoverScalarExtension (k := k) (E := E) C.equations C.phase C.unit

theorem ClosedFibrePresentation.residueCoverExtension_action {k E : Type} [Field k] [Fintype k]
    [Field E] [Fintype E] [Algebra k E] (j : E →ₐ[k] Alg k) {m n : ℕ} (z : Vec E m) (A : Phase k m n)
    (C : ClosedFibrePresentation (parameterResidueField (extendVec j.toRingHom z)).val A
      (residueParameter (extendVec j.toRingHom z))) (g : PhaseDeck k) :
    letI := (parameterFieldEmbedding j z).toRingHom.toAlgebra
    let h := polynomialCoverExtensionMap (k := k) (E := E) C.equations C.phase C.unit
    let C' := C.extendResidue j z A
    let d := arithmeticDeckOperator (Ideal.Quotient.mk C.equations C.phase) (Ideal.Quotient.mk C.equations C.unit) g
    let d' := arithmeticDeckOperator (Ideal.Quotient.mk C'.equations C'.phase) (Ideal.Quotient.mk C'.equations C'.unit) g
    d'.toRingHom.comp h = h.comp d.toRingHom := by
  let F := parameterResidueField (extendVec j.toRingHom z)
  let : Algebra F E := (parameterFieldEmbedding j z).toRingHom.toAlgebra
  have : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq fun a ↦ ((parameterFieldEmbedding j z).commutes a).symm
  exact polynomialCoverScalarExtension_action (E := E) C.equations C.phase C.unit g

end DimensionGrowth.Deligne
