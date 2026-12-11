/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePhaseCoordinateGraph

/-! The shared WEIL2 realization reduces to constructible polynomial
supports outside the principal case, including arbitrary regular functions
by projection from their joint graph. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def RemainingPolynomialFibreSpectra (seed : EtaleData) (ι : Coeff →+* ℂ) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (m n : ℕ) (A : Phase k m n) (ψ : AddChar k ℂ),
    ringChar k ≠ 2 → A.definedOver → (∃ b, A.bounded b) → ψ ≠ 1 → ∀ t : Vec (Alg k) m,
    (A.domain t).Infinite → ConstructiblePhaseModel (k := k) (A.domain t) (A.value t) →
    ConstructiblePhaseModel (k := k) (A.domain t) (A.unit t) →
    ¬ PrincipalPhaseFibre A t → Nonempty (CompactFibreSpectrum seed ι A ψ t)

private theorem polynomialFibreSpectrum (seed : EtaleData) (ι : Coeff →+* ℂ)
    (h : RemainingPolynomialFibreSpectra seed ι) {k : Type} [Field k] [Fintype k] {m n : ℕ}
    (A : Phase k m n) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (desc : A.definedOver)
    {b : ℕ} (size : A.bounded b) (nt : ψ ≠ 1) (t : Vec (Alg k) m) (inf : (A.domain t).Infinite)
    (P Q : Poly (Alg k) n) (val : represents P (A.domain t) (A.value t)) (unit : represents Q (A.domain t) (A.unit t)) :
    Nonempty (CompactFibreSpectrum seed ι A ψ t) := by
  let S := A.domain t
  have cx : ∃ c, complexity S c := Phase.nullaryDomain_constructible (A.geometricFibre_bounded size t)
  let M : ConstructiblePhaseModel (k := k) S (A.value t) :=
    { polynomialConstructibleModel S P cx inf.nonempty with evaluation_eq := fun x hx ↦ val x.val hx }
  let U : ConstructiblePhaseModel (k := k) S (A.unit t) :=
    { polynomialConstructibleModel S Q cx inf.nonempty with evaluation_eq := fun x hx ↦ unit x.val hx }
  by_cases principal : PrincipalPhaseFibre A t
  · obtain ⟨_,_,g,hg⟩ := principal
    exact compactFibreSpectrum_principal seed ι A ψ t desc size M U g hg odd
  · exact h k m n A ψ odd desc ⟨b,size⟩ nt t inf M U principal

theorem nonprincipalSpectra_of_polynomialFibres (seed : EtaleData) (ι : Coeff →+* ℂ)
    (h : RemainingPolynomialFibreSpectra seed ι) : RemainingNonprincipalSpectra seed ι := by
  intro k _ _ m n A ψ odd desc size nt t inf _ _ _
  by_cases reps : ∃ P Q, represents P (A.domain t) (A.value t) ∧ represents Q (A.domain t) (A.unit t)
  · obtain ⟨P,Q,v,u⟩ := reps
    exact polynomialFibreSpectrum seed ι h A ψ odd desc size.choose_spec nt t inf P Q v u
  · let B := phaseCoordinateGraph A
    have big : (B.domain t).Infinite := by
      intro finite
      apply inf
      apply (finite.image (front (n := 2))).subset
      intro x hx
      exact ⟨_,section_mem _ _ _ x hx,front_section _ _ x⟩
    have v (y : Vec (Alg k) (n+2)) (_ : y ∈ B.domain t) : eval y (coordinate 0) = B.value t y := by
      simp [B,coordinate,phaseCoordinateGraph,back]
    have u (y : Vec (Alg k) (n+2)) (_ : y ∈ B.domain t) : eval y (coordinate 1) = B.unit t y := by
      simp [B,coordinate,phaseCoordinateGraph,back]
    obtain ⟨D⟩ := polynomialFibreSpectrum seed ι h B ψ odd (phaseCoordinateGraph_definedOver A desc)
      (phaseCoordinateGraph_bounded A size.choose_spec).choose_spec nt t big _ _ v u
    exact compactFibreSpectrum_of_coordinateGraph A seed ι t desc size.choose_spec odd inf.nonempty reps ψ D

theorem referenceEtale_traceAndWeights_of_polynomialFibres (seed : EtaleData)
    (h : RemainingPolynomialFibreSpectra seed geometricCoefficientEmbedding) :
    Claim.traceAndWeights referenceEtale :=
  referenceEtale_traceAndWeights_of_nonprincipalSpectra seed
    (nonprincipalSpectra_of_polynomialFibres seed geometricCoefficientEmbedding h)

end DimensionGrowth.Deligne
