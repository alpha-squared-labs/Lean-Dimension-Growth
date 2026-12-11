/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierCoinducedFixedRanks
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteSwan
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic

/-! The geometric Swan term of a character induced to an arbitrary finite
quotient depends only on its kernel in the inducing subgroup. -/
public noncomputable section
open Module MeasureTheory
open scoped WithZero ENNReal Classical
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity
variable {G S : Type} [Group G] [Field S] (H : Subgroup G)
variable (χ ψ : H →* Sˣ) (same : χ.ker = ψ.ker)
set_option quotPrecheck false
local notation "induce" η:arg => Representation.coind H.subtype (characterLine η)

/-- The ambient dimension of the coinduced line is independent of the character. -/
theorem coindCharacter_finrank (η : H →* Sˣ) :
    finrank S (Representation.coindV H.subtype (characterLine η)) =
      finrank S (Quotient (QuotientGroup.rightRel H) → S) :=
  (TauCeti.Rep.coindSubtypeEquivPi (S := H) (Rep.of (characterLine η))).finrank_eq

include same in
/-- Local codimension equality holds at every subgroup, even for wild ramification. -/
theorem coindFixedCodim_eq_of_ker_eq (I : Subgroup G) :
    inertiaFixedCodim (induce χ) I = inertiaFixedCodim (induce ψ) I := by
  exact congrArg₂ Nat.sub ((coindCharacter_finrank H χ).trans (coindCharacter_finrank H ψ).symm) (coindFixed_finrank_eq_of_ker_eq H I χ ψ same)

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

include same in
/-- Equality on the actual absolute Swan integrals at each chosen puncture. -/
theorem coefficientSwan_coind_eq_of_ker_eq (π : Gal(Ω/F) →* G) (O : ValuationSubring Ω) :
    coefficientSwan O ((induce χ).comp π) = coefficientSwan O ((induce ψ).comp π) := by
  unfold coefficientSwan
  apply lintegral_congr
  intro t
  by_cases pos : t ∈ Set.Ioi (0 : ℝ)
  · simp only [Set.indicator_of_mem pos]
    rw [inertiaFixedCodim_quotient (induce χ) π (Representation.Equiv.refl _),
      inertiaFixedCodim_quotient (induce ψ) π (Representation.Equiv.refl _),
      coindFixedCodim_eq_of_ker_eq H χ ψ same]
  · simp only [Set.indicator_of_notMem pos]

/-- The same comparison holds on the finite Galois level with its upper filtration. -/
theorem quotientUpperSwan_coind_eq_of_ker_eq {N : Type} [Field N] [Algebra F N]
    [FiniteDimensional F N] (J : Subgroup (Gal(N/F))) (α β : J →* Sˣ) (h : α.ker = β.ker)
    (w : Valuation N ℤᵐ⁰) :
    quotientUpperSwan F w (Representation.coind J.subtype (characterLine α)) =
      quotientUpperSwan F w (Representation.coind J.subtype (characterLine β)) := by
  unfold quotientUpperSwan
  simp only [coindFixedCodim_eq_of_ker_eq J α β h]

include same in
/-- For two characters with the same kernel, equality of their actual compact
Euler characteristics transfers GOS between the two original lisse systems. -/
theorem coindEulerPoincare_iff_of_compactEuler [Finite S] {K : Type} [Field K]
    {U : AlgebraicGeometry.Scheme.{0}} [IrreducibleSpace U] (j : U ⟶ binaryProjectiveLine K)
    [AlgebraicGeometry.IsOpenImmersion j] [Fintype (punctures K j)]
    (π : GeometricGroup K →* G) (O : punctures K j → ValuationSubring (GenericPoint K))
    (A : GenericCurveLocalSystem K j ((induce χ).comp π)) (B : GenericCurveLocalSystem K j ((induce ψ).comp π))
    (eq : A.compactEuler = B.compactEuler) : A.eulerPoincare O ↔ B.eulerPoincare O := by
  unfold GenericCurveLocalSystem.eulerPoincare
  simp only [eq, coindCharacter_finrank H χ, coindCharacter_finrank H ψ, coefficientSwan_coind_eq_of_ker_eq H χ ψ same]

end DimensionGrowth.Fourier
