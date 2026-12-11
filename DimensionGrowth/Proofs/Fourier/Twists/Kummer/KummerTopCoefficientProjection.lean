/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.Kummer.KummerPermutationCompactComparison

public noncomputable section

namespace DimensionGrowth
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open KummerSign EtaleCompactSections EtaleBaseChange EtaleLinearHom
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The coefficient projection for finite étale square-root covers suffices
for the original top-compact comparison, with finiteness supplied by the
ordinary compact module on the same double cover. -/
theorem kummerTopCompactComparison_of_coefficientProjection (ι : Coeff →+* ℂ)
    (proj : ∀ (A : Type) [CommRing A] (u : A) (et : Algebra.Etale A (Cover u))
      (R : Type) [CommRing R] (D : ℕᵒᵖ ⥤ AffineModules A R),
      let π := Spec.algebraMap A (Cover u)
      Nonempty ((tensorDiagram D).obj (permutationSheaf u et R) ≅
        (D ⋙ arithmeticPullback π (ModuleCat.{0} R)) ⋙ push π R)) :
    KummerTopCompactComparison ι := by
  intro k _ _ p n m b c T size cover _ z e _ _ _ nt odd ψ _ w
  let U := polynomialConstructibleModel (T.domain z) (T.kummerUnitPolynomial z)
    ⟨b,T.baseFibre_complexity size z⟩ (inhabited_of_nontrivialUnit _ _ nt)
  let nz := T.kummerUnitPolynomial_nonzero z size
  obtain ⟨cmp⟩ := T.kummerPermutationCompactIso_of_projection z w size cover odd nt
    ((proj U.unitChart _ (U.unitChartEtale odd nz) (Integral k) _).some) ι ψ (2*e)
  have := T.kummerCover.ordinaryPolynomialCompactModule_finite cover z w odd ι ψ (2*e)
  exact ⟨Module.Finite.equiv cmp.symm.toLinearEquiv,⟨cmp⟩⟩

end DimensionGrowth
