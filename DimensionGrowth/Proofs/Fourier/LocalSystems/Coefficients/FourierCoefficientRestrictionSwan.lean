/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveScalarRanks
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCoordinateConstituents
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.StrongMixInertiaCoefficients
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.MatrixCoinvariantFrobenius
public import TauCeti.RepresentationTheory.BaseChange.Invariants
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Swan conductors over a coefficient field and on its rational matrix restriction. -/
public noncomputable section
open Module MeasureTheory Stacks.EtaleCohomology Matrix
open scoped ENNReal MatrixGroups TensorProduct
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A continuous representation over a finite coefficient field extension
gives a continuous restricted matrix representation in every chosen basis. -/
theorem continuous_restrictScalarsMatrices {R F : Type} {G : Type*} [NontriviallyNormedField R] [CompleteSpace R]
    [Field F] [Algebra R F] [FiniteDimensional R F] [TopologicalSpace F] [IsTopologicalRing F]
    [T2Space F] [ContinuousSMul R F] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d r : ℕ} (b : Basis (Fin d) R F) (σ : G →* GL (Fin r) F) (hσ : Continuous σ) :
    Continuous (restrictScalarsRep b σ) := by
  apply continuous_restrictScalarsRep
  have block := (Algebra.leftMulMatrix b).toLinearMap.continuous_of_finiteDimensional
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  obtain ⟨⟨i,l⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j,m⟩,rfl⟩ := finProdFinEquiv.surjective j
  simp only [restrictScalarsMatrix_apply]
  have val := (Units.continuous_iff.mp hσ).1
  have entry := continuous_pi_iff.mp (continuous_pi_iff.mp val i) j
  exact (continuous_apply m).comp ((continuous_apply l).comp (block.comp entry))

/-- Scalar extension preserves the absolute Swan integral even for infinite
monodromy: free extension of the coefficient field commutes with the fixed
vectors of every upper-numbering subgroup. -/
theorem coefficientSwan_fieldExtension {R F Ω V : Type} [Field R] [Field F] [Field Ω] [Algebra F Ω]
    [AddCommGroup V] [Module R V] (A : Type) [Field A] [Algebra R A]
    (ρ : Representation R (Gal(Ω/F)) V) (O : ValuationSubring Ω) :
    coefficientSwan O (extendLattice A ρ) = coefficientSwan O ρ := by
  have codim (I : Subgroup (Gal(Ω/F))) : inertiaFixedCodim (extendLattice A ρ) I = inertiaFixedCodim ρ I := by
    have eq := (Representation.invariantsBaseChangeEquivOfFree (ρ.comp I.subtype) (A := A)).finrank_eq.symm
    have same : extendLattice A ρ = Representation.baseChange A ρ := MonoidHom.ext fun g ↦ by
      rw [Representation.baseChange_apply]; rfl
    rw [Representation.baseChange_comp, ← same] at eq
    rw [inertiaFixedCodim,inertiaFixedCodim,eq,Module.finrank_baseChange,Module.finrank_baseChange]
  simp only [coefficientSwan,codim]

/-- The coordinates of restriction of scalars intertwine the original action
on the underlying vector space with the restriction matrix used by Stacks. -/
def restrictScalarsMatrixEquiv {R E G : Type} [Field R] [Field E] [Algebra R E] [Group G]
    {d r : ℕ} (b : Basis (Fin d) R E) (σ : G →* GL (Fin r) E) :
    (residualRestrictScalars R (matrixRepresentation σ)).Equiv (matrixRepresentation (restrictScalarsRep b σ)) := by
  let e : (Fin r → E) ≃ₗ[R] (Fin (r*d) → R) :=
    (LinearEquiv.piCongrRight fun _ : Fin r ↦ b.equivFun).trans
      ((LinearEquiv.piCurry R (κ := fun _ : Fin r ↦ Fin d) (fun _ _ ↦ R)).symm.trans
        (LinearEquiv.funCongrLeft R R (Equiv.sigmaEquivProd _ _ |>.trans finProdFinEquiv).symm))
  refine .mk e (fun g ↦ LinearMap.ext (fun x ↦ ?_))
  exact (restrictScalarsMatrix_mulVec_restrictScalarsCoords b (σ g).val x).symm

/-- In Stacks' restriction matrices over `R`, the absolute conductor at the
same place is the field degree times its value over `E`, also after extending
the restricted representation to any larger coefficient field. -/
theorem coefficientSwan_restrictScalarsMatrices {R E A F Ω : Type} [Field R] [Field E] [Field A]
    [Algebra R E] [Algebra R A] [Field F] [Field Ω] [Algebra F Ω] {d r : ℕ}
    (b : Basis (Fin d) R E) (σ : Gal(Ω/F) →* GL (Fin r) E) (O : ValuationSubring Ω) :
    coefficientSwan O (extendLattice A (matrixRepresentation (restrictScalarsRep b σ))) =
      (d : ℝ≥0∞) * coefficientSwan O (matrixRepresentation σ) := by
  rw [coefficientSwan_fieldExtension, ← coefficientSwan_equiv O (restrictScalarsMatrixEquiv b σ),
    coefficientSwan_restrictScalars,Module.finrank_eq_card_basis b,Fintype.card_fin]
end DimensionGrowth.Fourier
