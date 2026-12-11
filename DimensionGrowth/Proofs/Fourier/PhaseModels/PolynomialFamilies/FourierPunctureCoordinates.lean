/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Families.FourierCurveGenericPoint
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveGeometricPoints
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilPunctureSwan

/-! The actual open of the projective line indexed by a finite set of
homogeneous-coordinate punctures, with the places of its coordinate field. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EllipticArtinSchreier
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [IsAlgClosed K] (P : Finset (Point K 2))
local notation "X" => binaryProjectiveLine K
local instance : IsIntegral (X) := lineIntegral K

/-- Remove exactly the closed points given by the homogeneous coordinates. -/
def coordinatePuncturedLine : (X).Opens :=
  ⟨(⋃ x : P, {(Marmon.projectiveClosedPointEquiv x.val).val})ᶜ,
    (isClosed_iUnion_of_finite (fun x : P ↦ (Marmon.projectiveClosedPointEquiv x.val).property)).isOpen_compl⟩

theorem mem_coordinatePuncturedLine (z : X) :
    z ∈ coordinatePuncturedLine K P ↔ ∀ x : P, (Marmon.projectiveClosedPointEquiv x.val).val ≠ z := by
  simp [coordinatePuncturedLine,ne_comm]

instance coordinatePuncturedLine_nonempty : Nonempty (coordinatePuncturedLine K P).toScheme := by
  refine ⟨⟨genericPoint (X),(mem_coordinatePuncturedLine K P _).mpr ?_⟩⟩
  intro x eq
  have closed := (Marmon.projectiveClosedPointEquiv x.val).property
  rw [eq] at closed
  have whole : ({genericPoint (X)} : Set (X)) = Set.univ :=
    closed.closure_eq.symm.trans (genericPoint_spec (X)).def
  have top : parameterInfinity K = genericPoint (X) := Set.mem_singleton_iff.mp
    (whole.symm ▸ Set.mem_univ (parameterInfinity K))
  apply (notMem_parameterLineChart_iff K _).mpr rfl
  rw [top, ← rationalLinePoint_apply K (default : PrimeSpectrum (RatFunc K))]
  exact ⟨_,rfl⟩

instance coordinatePuncturedLine_irreducible : IrreducibleSpace (coordinatePuncturedLine K P).toScheme where
  toPreirreducibleSpace := inferInstanceAs (PreirreducibleSpace (coordinatePuncturedLine K P))
  toNonempty := coordinatePuncturedLine_nonempty K P

/-- The equivalence identifies each puncture individually with its
given homogeneous coordinates. -/
def coordinatePunctureEquiv : P ≃ punctures K (coordinatePuncturedLine K P).ι := by
  let v (x : P) : punctures K (coordinatePuncturedLine K P).ι :=
    ⟨(Marmon.projectiveClosedPointEquiv x.val).val, by
      rw [Scheme.Opens.range_ι]
      exact fun inside ↦ (mem_coordinatePuncturedLine K P _).mp inside x rfl⟩
  apply Equiv.ofBijective v
  constructor
  · intro x y h
    have points : (Marmon.projectiveClosedPointEquiv x.val).val = (Marmon.projectiveClosedPointEquiv y.val).val :=
      congrArg (fun a : punctures K (coordinatePuncturedLine K P).ι ↦ a.val) h
    exact Subtype.ext (Marmon.projectiveClosedPointEquiv.injective (Subtype.ext points))
  · rintro ⟨z,out⟩
    rw [Scheme.Opens.range_ι] at out
    obtain ⟨x,h⟩ := Classical.not_forall.mp (mt (mem_coordinatePuncturedLine K P _).mpr out)
    exact ⟨x,Subtype.ext (Classical.not_not.mp h)⟩

theorem coordinatePunctureEquiv_apply (x : P) :
    (coordinatePunctureEquiv K P x).val = (Marmon.projectiveClosedPointEquiv x.val).val := rfl

end DimensionGrowth.Fourier
