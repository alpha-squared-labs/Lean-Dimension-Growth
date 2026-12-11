/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedFreeSpaceSheafTower
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.GeometricKummerCoverLevel

/-! The integral additive coefficient in new affine coordinates, with its
full system of precision maps. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist.FiniteCoefficients

/-- Pulling a phase through an affine morphism gives the regular tower of
the pulled-back phase on a Noetherian spectrum. -/
@[no_expose] def phaseCoordinatePullback {k A B : Type} [Field k] [Fintype k]
    [CommRing A] [Nontrivial A] [Algebra k A] [CommRing B] [Nontrivial B] [Algebra k B]
    [IsNoetherian (Spec (.of B))] (φ : A →+* B)
    (base : ∀ x, φ (algebraMap k A x) = algebraMap k B x) (r : A) (s : B) (eq : φ r = s) :
    fourierIntegralLevelDiagram (k := k) r ⋙
      arithmeticPullback (Spec.map (CommRingCat.ofHom φ)) (ModuleCat.{0} (Integral k)) ≅
      fourierIntegralLevelDiagram (k := k) s := by
  apply regularResidualSheafTowerIso s
  · intro n
    have := phaseLevel_successor_epi (k := k) r n
    exact (arithmeticPullback (Spec.map (CommRingCat.ofHom φ)) (ModuleCat.{0} (Integral k))).map_epi _
  · exact fun n ↦ ⟨fourierIntegralLevel_pullback_nontrivial φ base r s eq n⟩

end DimensionGrowth.EndpointOrthogonality
