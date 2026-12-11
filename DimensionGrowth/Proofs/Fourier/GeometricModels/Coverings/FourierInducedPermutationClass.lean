/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveArtinInduction
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierPermutationConductor

/-! Identify the function space on the geometric sheets with the
permutation class used by modular induction over the same field. -/
public noncomputable section
open TauCeti
open scoped MonoidAlgebra
namespace DimensionGrowth.Fourier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (S G X : Type) [Field S] [Group G] [MulAction G X] [Finite X]

/-- Finite formal linear combinations and functions on the actual sheets
have the same action, including the inverse in the function representation. -/
def functionPermutationEquiv :
    (Representation.ofMulAction S G X).Equiv (sheetPermutationAction S G X) where
  toLinearEquiv := (MonoidAlgebra.coeffLinearEquiv S).trans (Finsupp.linearEquivFunOnFinite S S X)
  isIntertwining' g := by
    apply LinearMap.ext
    intro a
    funext x
    exact Representation.coeff_ofMulAction g a x

/-- The geometric function representation defines the usual permutation
class over the original coefficient field. -/
theorem functionPermutationClass [Finite G] :
    residualClass (FDRep.of (sheetPermutationAction S G X)) = permK0 S G X := by
  exact (permK0_eq_of_equiv S X _ (functionPermutationEquiv S G X)).symm

/-- The class of the function space on the cosets is the image of the
unit class under induction from the corresponding subgroup. -/
theorem inducedUnit_eq_functionPermutationClass [Finite G] (H : Subgroup G) :
    indK0 S H 1 = residualClass (FDRep.of (sheetPermutationAction S G (G ⧸ H))) := by
  rw [indK0_one, functionPermutationClass]
end DimensionGrowth.Fourier
