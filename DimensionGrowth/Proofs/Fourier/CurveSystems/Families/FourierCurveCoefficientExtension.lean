/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualScalarExtension
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierSwanScalarExtension
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveRestrictedCharacters

/-! The Euler and Swan terms of the original marked curve may be computed
after a finite extension of its binary coefficient field. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Module TauCeti
open scoped MonoidAlgebra TensorProduct Classical
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier EtaleCompactSections ArtinSchreierInfinity

variable {R : Type} [Field R] [Finite R] [CharP R 2]
    (S : Type) [Field S] [Algebra R S] [Finite S]
    {G : Type} [Group G] [Finite G] {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    {U : Scheme.{0}} [IrreducibleSpace U] (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j]
    (π : GeometricGroup K →* G) (desc : (curveGenericMonodromy K j).toMonoidHom.ker ≤ π.ker)
    (op : IsOpen (π.ker : Set (GeometricGroup K))) (A : FDRep R G)
    (L : GenericCurveLocalSystem K j (A.ρ.comp π))
    (M : GenericCurveLocalSystem K j ((Representation.baseChange S A.ρ).comp π))

include desc op in
/-- Any two realizations on the original open have the same numerical compact Euler
characteristic before and after extension to a finite coefficient field. -/
theorem compactEuler_baseChange : M.compactEuler = L.compactEuler := by
  let T := FDRep.of (residualRestrictScalars R (Representation.baseChange S A.ρ))
  let B := quotientResidualSystem j π desc op T
  have scal (d : ℕ) := M.compactRank_restrictScalars R B d
  have small : B.compactEuler = (finrank R S : ℤ) * M.compactEuler := by
    unfold GenericCurveLocalSystem.compactEuler moduleCurveEuler
    rw [scal 0, scal 1, scal 2]
    push_cast
    ring
  have fromClass := congrArg (quotientCompactEulerK0 j π desc op) (residualClass_restrict_baseChange S A)
  change quotientCompactEulerK0 j π desc op (residualClass T) = _ at fromClass
  have right := quotientCompactEulerK0_of j π desc op A L
  have left := quotientCompactEulerK0_of j π desc op T B
  rw [show quotientCompactEulerK0 j π desc op (residualClass T) = _ from left,
    map_nsmul, show quotientCompactEulerK0 j π desc op (residualClass A) = _ from right,
    small, nsmul_eq_mul] at fromClass
  exact mul_left_cancel₀ (by exact_mod_cast (Module.finrank_pos (R := R) (M := S)).ne') fromClass

include desc op in
/-- GOS on the actual punctures, before and after extending the coefficient field
of the finite generic quotient. The valuations are unchanged. -/
theorem eulerPoincare_baseChange_iff [Fintype (punctures K j)]
    (O : punctures K j → ValuationSubring (GenericPoint K)) :
    M.eulerPoincare O ↔ L.eulerPoincare O := by
  unfold GenericCurveLocalSystem.eulerPoincare
  simp only [compactEuler_baseChange S j π desc op A L M, Module.finrank_baseChange,
    coefficientSwan_baseChange]

end DimensionGrowth.Fourier
