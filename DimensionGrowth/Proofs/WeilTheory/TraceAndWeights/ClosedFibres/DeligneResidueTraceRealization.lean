/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneResidueCanonicalRoots
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneResidueUnifiedSignedRank
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePolynomialFibreRealization
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePolynomialFibreRealization
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleResidueFunctions

/-! Closing the public realization using the numerical trace formula for
the actual canonical polynomial cut. Its roots, weights and multiplicities
are computed from the signed arithmetic Frobenius on that cut. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 750000

section Fibre
variable {k : Type} [Field k] [Fintype k] {m n : ℕ} (A : Phase k m n) (t : Vec (Alg k) m)
    (M : ConstructiblePhaseModel (k := k) (A.domain t) (A.value t))
    (U : ConstructiblePhaseModel (k := k) (A.domain t) (A.unit t))
local notation "F₀" => ↥(parameterResidueField t)
local notation "I₀" => residueClosureIdeal A t
local notation "π₀" => Ideal.Quotient.mk (I₀)
local notation "h₀" => residueClosureRingMap A t
variable (P Q : Poly (parameterResidueField t) n)
local notation "q₀" => Ideal.Quotient.mk (I₀) Q
local notation "B₀" => Localization.Away (q₀)
local instance traceRealizationUnitAlgebra : Algebra (F₀) (B₀) := coordinateUnitAlgebra (I₀) Q
variable (eqQ : residueClosureRingMap A t (Ideal.Quotient.mk (residueClosureIdeal A t) Q) = U.phase) (odd : ringChar k ≠ 2) (nz : ∀ x ∈ A.domain t, A.unit t x ≠ 0)
    (J : CompactificationOf (Over.mk (Spec.algebraMap (parameterResidueField t)
      (Localization.Away (Ideal.Quotient.mk (residueClosureIdeal A t) Q))))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (p a : ℕ) [Fact p.Prime] [CharP (parameterResidueField t) p] (card : Fintype.card (parameterResidueField t) = p^a)
local notation "rs" => residueCanonicalRoots A t U P Q eqQ odd nz J ι ψ p a card

def ResiduePowerTrace : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [Algebra k E] (j : E →ₐ[k] Alg k) (z : Vec E m),
    extendVec j.toRingHom z = t → extensionSum A j ψ z =
      alternatingRootPowers n (parameterExtensionDegree j z) (rs)

theorem compactFibreSpectrum_of_residuePowerTrace (seed : EtaleData) (desc : A.definedOver)
    {b : ℕ} (cx : complexity (A.domain t) b) (eqP : (h₀) ((π₀) P) = M.phase) (hp : 2 ≠ p)
    (trace : ResiduePowerTrace A t U P Q eqQ odd nz J ι ψ p a card) :
    Nonempty (CompactFibreSpectrum seed ι A ψ t) := by
  refine ⟨⟨(rs),fun i ↦ ?_,fun i ↦ ?_,trace⟩⟩
  · exact (residueCanonicalRoots_card_weight A t U P Q eqQ odd nz J ι ψ p a card hp i).1.trans
      (originalSignedArithmeticRank A t M U P Q desc cx eqP eqQ odd nz J (seed.withBettiGraphRanks ι) ι ψ i)
  · exact (residueCanonicalRoots_card_weight A t U P Q eqQ odd nz J ι ψ p a card hp i).2

/-- Exact numerical comparison on the canonical cut, restricted to the
infinite nonprincipal polynomial supports of the remaining public case. -/
def PolynomialFibrePowerTraces (ι : Coeff →+* ℂ) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (m n : ℕ) (A : Phase k m n) (ψ : AddChar k ℂ),
    ∀ (odd : ringChar k ≠ 2), A.definedOver → (∃ b, A.bounded b) → ψ ≠ 1 → ∀ t : Vec (Alg k) m,
    (A.domain t).Infinite → ¬ PrincipalPhaseFibre A t →
    ∀ (M : ConstructiblePhaseModel (k := k) (A.domain t) (A.value t))
      (U : ConstructiblePhaseModel (k := k) (A.domain t) (A.unit t)) (P Q : Poly (parameterResidueField t) n),
    residueClosureRingMap A t (Ideal.Quotient.mk (residueClosureIdeal A t) P) = M.phase →
    ∀ (eqQ : residueClosureRingMap A t (Ideal.Quotient.mk (residueClosureIdeal A t) Q) = U.phase)
      (nz : ∀ x ∈ A.domain t, A.unit t x ≠ 0) (p a : ℕ) [Fact p.Prime] [CharP (parameterResidueField t) p]
      (card : Fintype.card (parameterResidueField t) = p^a), 2 ≠ p → ∃ J,
        ResiduePowerTrace A t U P Q eqQ odd nz J ι ψ p a card

end Fibre

theorem polynomialFibreSpectra_of_powerTraces (seed : EtaleData) (ι : Coeff →+* ℂ) (h : PolynomialFibrePowerTraces ι) :
    RemainingPolynomialFibreSpectra seed ι := by
  unfold RemainingPolynomialFibreSpectra
  intro k _ _ m n A ψ odd desc size nontriv t infinite M U np
  obtain ⟨b,hb⟩ := size
  obtain ⟨c,cx⟩ := Phase.nullaryDomain_constructible (A.geometricFibre_bounded hb t)
  obtain ⟨P,Q,hP,hQ⟩ := residueModel_parameters A t desc M U
  have eqP := (residueClosureRingMap_class A t P).trans hP
  have eqQ := (residueClosureRingMap_class A t Q).trans hQ
  have nz (x) (hx : x ∈ A.domain t) : A.unit t x ≠ 0 := by
    have h := hb.2.2.2.2.2 (Fin.append t x)
    simpa [joint,front,back] using h (by simpa [joint,front,back] using hx)
  let p := ringChar k
  have : CharP (parameterResidueField t) p := (Algebra.charP_iff k (parameterResidueField t) p).mp inferInstance
  let card := FiniteField.card (parameterResidueField t) p
  have : Fact p.Prime := ⟨card.choose_spec.1⟩
  obtain ⟨J,trace⟩ := h k m n A ψ odd desc ⟨b,hb⟩ nontriv t infinite np M U P Q eqP eqQ nz
    p card.choose card.choose_spec.2 (Ne.symm odd)
  exact compactFibreSpectrum_of_residuePowerTrace A t M U P Q eqQ odd nz J ι ψ p card.choose card.choose_spec.2
    seed desc cx eqP (Ne.symm odd) trace

theorem referenceEtale_traceAndWeights_of_powerTraces (h : PolynomialFibrePowerTraces geometricCoefficientEmbedding) :
    Claim.traceAndWeights referenceEtale :=
  referenceEtale_traceAndWeights_of_polynomialFibres etaleSignature_nonempty.some
    (polynomialFibreSpectra_of_powerTraces _ _ h)

end DimensionGrowth.Deligne
