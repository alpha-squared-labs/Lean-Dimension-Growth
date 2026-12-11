/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineBoundaryDimension
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineSpaceNormalization

/-! Noether normalization reduces the affine input of `Claim.fourierSupport` to the ordinary
étale dimension of positive-dimensional standard affine spaces. -/

@[expose] public noncomputable section
open AlgebraicGeometry
namespace DimensionGrowth
open scoped EtaleCompactSections.BoundaryCoefficients

/-- The affine-space bounds through degree d imply the affine bound on
every finite-type chart of dimension at most d over a separably closed field. -/
theorem fourierAffineDimensionBound_of_affineSpace {K : Type} [Field K] [IsSepClosed K] (d : ℕ)
    (spaces : ∀ i, 0 < i → i ≤ d →
      (Spec (.of (MvPolynomial (Fin i) K))).etaleCohomologicalDimension ≤ i) :
    FourierAffineDimensionBound K d :=
  fun Y _ f _ dim ↦ fourierAffineSchemeDimension_of_affineSpace d spaces Y f dim

/-- On every qcqs finite-type scheme of dimension at most d the ordinary
étale dimension is at most 2d if the standard affine i-spaces through d have
étale dimension at most i. The case d = 0 has no affine-space hypothesis. -/
theorem fourierFiniteTypeDimensionBound_of_affineSpace {K : Type} [Field K] [IsSepClosed K] (d : ℕ)
    (spaces : ∀ i, 0 < i → i ≤ d →
      (Spec (.of (MvPolynomial (Fin i) K))).etaleCohomologicalDimension ≤ i) :
    FourierFiniteTypeDimensionBound K d :=
  fourierFiniteTypeDimensionBound_of_affine d (fourierAffineDimensionBound_of_affineSpace d spaces)

/-- At a fixed boundary dimension it suffices to bound that single affine
space. Every lower-dimensional Noether normalization embeds as a closed
coordinate subspace of the same target. -/
theorem fourierFiniteTypeDimensionBound_of_oneAffineSpace {K : Type} [Field K] [IsSepClosed K] (d : ℕ)
    (space : (Spec (.of (MvPolynomial (Fin d) K))).etaleCohomologicalDimension ≤ d) :
    FourierFiniteTypeDimensionBound K d := by
  apply fourierFiniteTypeDimensionBound_of_affine
  intro Y _ f _ dim
  obtain ⟨i,le,π,fin,_⟩ := EtaleNearbyCycles.finiteProjection_to_affineSpace f d dim
  let φ := (MvPolynomial.killCompl (R := K) (Fin.castLE_injective le)).toRingHom
  let j := Spec.map (CommRingCat.ofHom φ)
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ fun P ↦
    ⟨MvPolynomial.rename (Fin.castLE le) P,MvPolynomial.killCompl_rename_app _ P⟩
  exact (fourierFiniteProjection_cohomologicalDimension π).trans
    ((fourierFiniteProjection_cohomologicalDimension j).trans space)

/-- In positive boundary dimension the original support theorem needs
only the ordinary dimension bound for standard affine spaces. -/
theorem fourierSupport_of_affineSpaceBoundaryTopRank (H : EtaleData)
    (fourier : Claim.perverseFourierInput H)
    (spaces : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ i, 0 < i →
      (Spec (.of (MvPolynomial (Fin i) (Alg k)))).etaleCohomologicalDimension ≤ i)
    (top : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ e,
      FourierStacksExtTopDegree (Alg k) (e+2))
    (compare : FourierConstructibleTopRankComparison H) : supportStatement H false :=
  fourierSupport_of_constructibleTopRank_from_surfaces H fourier (fun k _ _ odd _ ↦
    fourierFiniteTypeDimensionBound_of_affineSpace _ (fun i pos _ ↦ spaces k odd i pos)) top compare

end DimensionGrowth
