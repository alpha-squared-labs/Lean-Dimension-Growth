/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryRationalFrame
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointRows
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.ZeroCentreFiniteBase

/-! The common zero of the five ternary quadrics, pulled back to the
original eight-dimensional affine space. This choice is independent
of the additive character. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- The deleted locus in the original rational frame has codimension
at least two and is defined by five quadrics. Its rational complement
is exactly the nonzero endpoint-output mask. -/
theorem fiveTernary_originalMask {k : Type} [Field k]
    (e : Vec k 8 ≃ₗ[k] (Vec k 5 × Vec k 3)) (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5)
    (defn : ∀ i,M.outputs i=geometric (H.outputs i)) :
    ∃ Z : Set (Vec (Alg k) 8), complexity Z 17 ∧ codimAtLeast Z 2 ∧
      {x : Vec k 8 | ¬geomGrid Z x}={x | H.mapValue (e x).2≠0} := by
  apply normalOutput_deletedLocus e H M defn
  exact Or.inr ⟨by decide,affineDim_le_of_dimAtMost
    (normalForms_finiteBase_zeroFiber_dimAtMost M (fiveTernary_base_subsingleton M (by decide)).finite)⟩

end DimensionGrowth
