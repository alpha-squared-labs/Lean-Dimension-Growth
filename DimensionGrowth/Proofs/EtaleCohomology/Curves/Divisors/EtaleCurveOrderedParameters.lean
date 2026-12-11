/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Divisors.CurveOrderedDivisorCoordinates
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.EtaleCurvePuncturedLinearSystems
public import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineConstructibleCoordinates

/-! Ordered affine coordinates for reduced classes on a proper smooth
curve, using a polynomial presentation of its single-puncture chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections
variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]
  [Algebra k C.functionField] {o : closedPoints C} (U : PuncturedAffineChart (k := k) o)
  {n : ℕ} (π : Poly k n →ₐ[k] U.coord)

/-- Evaluate fixed affine generators at the chosen punctured-curve point. -/
def PuncturedAffineChart.pointCoordinates (x : {x : closedPoints C // x ≠ o}) : Vec k n :=
  affinePresentationCoordinates π (U.rationalPointEquiv.symm x)

theorem PuncturedAffineChart.pointCoordinates_injective (onto : Function.Surjective π) :
    Function.Injective (U.pointCoordinates π) :=
  (affinePresentationCoordinates_injective π onto).comp U.rationalPointEquiv.symm.injective

variable (dim : topologicalKrullDim C = 1)
local notation "p" => ordinaryClosedPrincipalDivisor C dim

/-- For this fixed curve the parameter set provides all three required
maps for the reduced divisor class construction. Its ambient space uses
`M+1` degree coordinates followed by `M` blocks of `n` affine coordinates. -/
theorem PuncturedAffineChart.orderedParameters (onto : Function.Surjective π) (M : ℕ) :
    let T := reducedDivisorParameters (p) o M
    let S := CurveOrderedDivisor.locus o M (U.pointCoordinates π) T
    let A := CurveOrderedDivisor.readDivisor o M (U.pointCoordinates π)
    Set.MapsTo A S T ∧ Set.SurjOn A S T ∧ ∀ E, {x ∈ S | A x = E}.Finite :=
  CurveOrderedDivisor.parameterizes o M (U.pointCoordinates π) (U.pointCoordinates_injective π onto)
    _ (fun _ h ↦ ⟨h.1,h.2.2.1,h.2.1⟩)

variable [NeZero (2:k)] (f : C ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 1 f]

include f in
/-- A graph in the indicated fixed affine coordinates is the remaining
constructibility input to finiteness of the geometric Picard two-torsion. -/
theorem PuncturedAffineChart.picardTwoTorsion_of_orderedGraph (onto : Function.Surjective π) :
    ∃ M : ℕ, let T := reducedDivisorParameters (p) o M
      let S := CurveOrderedDivisor.locus o M (U.pointCoordinates π) T
      let A := CurveOrderedDivisor.readDivisor o M (U.pointCoordinates π)
      let N := (M+1)+M*n
      (∃ b, complexity {z : Vec k (N+N) | front z ∈ S ∧ back z ∈ S ∧
        ∃ (a : Additive C.functionFieldˣ) (t : ℤ),
          A (front z) - 2 • A (back z) = (p) a + t • WeilDivisor.ofPoint o} b) →
      Finite (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits C) 1) 2).ker := by
  obtain ⟨M,criterion⟩ := picardTwoTorsion_of_constructible_reducedParameters f dim o
  refine ⟨M,?_⟩
  obtain ⟨into,sur,mult⟩ := U.orderedParameters π dim onto M
  exact criterion _ _ _ into sur mult

end DimensionGrowth.EtaleCompactSections
