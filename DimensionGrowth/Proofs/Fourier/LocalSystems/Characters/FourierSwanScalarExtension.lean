/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteSwan
public import TauCeti.RepresentationTheory.BaseChange

/-! Extension of the coefficient field preserves the upper-numbering Swan
integral of any action factoring through a finite quotient. -/
public noncomputable section
open Module MeasureTheory
open scoped Classical ENNReal TensorProduct
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity
variable {R G V : Type} [Field R] [Group G] [Finite G] [AddCommGroup V] [Module R V]
    (S : Type) [Field S] [Algebra R S] (ρ : Representation R G V)

/-- The codimension of invariants at every subgroup survives scalar extension. -/
theorem inertiaFixedCodim_baseChange (I : Subgroup G) :
    inertiaFixedCodim (ρ.baseChange S) I = inertiaFixedCodim ρ I := by
  let e := Representation.invariantsBaseChangeEquiv (ρ.comp I.subtype) (A := S)
  have ranks := e.finrank_eq.symm
  rw [Representation.baseChange_comp] at ranks
  simp only [Module.finrank_baseChange] at ranks
  simp only [inertiaFixedCodim, Module.finrank_baseChange, ranks]

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

/-- The image of each absolute upper group in the finite quotient suffices,
even when the absolute subgroup itself is infinitely generated. -/
theorem coefficientSwan_baseChange (π : Gal(Ω/F) →* G) (O : ValuationSubring Ω) :
    coefficientSwan O ((ρ.baseChange S).comp π) = coefficientSwan O (ρ.comp π) := by
  unfold coefficientSwan
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · simp only [Set.indicator_of_mem ht]
    rw [inertiaFixedCodim_quotient (ρ.baseChange S) π (Representation.Equiv.refl _),
      inertiaFixedCodim_quotient ρ π (Representation.Equiv.refl _), inertiaFixedCodim_baseChange]
  · simp only [Set.indicator_of_notMem ht]

end DimensionGrowth.Fourier
