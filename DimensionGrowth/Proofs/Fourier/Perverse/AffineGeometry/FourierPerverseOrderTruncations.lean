/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseTruncationAlterationRange
public import DimensionGrowth.Proofs.Fourier.Perverse.SupportBounds.FourierPerverseImageScalarExtension
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderRepresentationLevels
import Mathlib.Algebra.Module.ZMod

/-! Finite-level perverse truncations over the original Fourier character order. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)

/-- The positive quotient of the character order is flat over the dyadic residue
ring at that very level. Its additive coordinates are automatically ZMod-linear. -/
theorem characterOrderLevelScalar_flat (a : ℕ) : (characterOrderLevelScalar ι ψ (a+1)).Flat := by
  let := (characterOrderLevelScalar ι ψ (a+1)).toAlgebra
  let e := orderResidueCoordinates ι ψ a
  let v := LinearEquiv.ofBijective (e.toAddMonoidHom.toZModLinearMap (2^(a+1))) e.bijective
  exact Module.Flat.of_linearEquiv v

variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] (m : ℕ) (hi : IsUnit (2 : Ω))
local notation "V" => Spec (.of (MvPolynomial (Fin m) Ω))
local notation "p" => fourierVectorBase Ω m

/-- Scalar restriction detects the ordinary higher-direct-image condition.
Together with the flat Ext comparison, the cyclic test constructs the triangles
over every finite flat coefficient algebra. -/
theorem hasVectorPerverseTruncations_of_flatScalarExtension {N : ℕ} [NeZero N]
    {A : Type} [CommRing A] [Finite A] (φ : ZMod N →+* A) (flat : φ.Flat)
    (unit : IsUnit (N : Ω)) (finite : SmoothStratumHigherDirectImages Ω m N) :
    HasVectorPerverseTruncations Ω m A := by
  apply hasVectorPerverseTruncations_of_smoothDirectImages_flat Ω m N A φ flat unit
  intro W _ _ j _ e _ L loc q pos bound
  exact lisseImage_of_finiteScalarRestriction φ j q (fun M lc ↦ finite j e M lc q pos bound) L loc

include hi
/-- Ordinary smooth-stratum tests at one dyadic precision give genuine perverse
truncations over the character order at that precision. -/
theorem characterOrderLevel_perverseTruncations_of_smoothDirectImages (a : ℕ)
    (finite : SmoothStratumHigherDirectImages Ω m (2^(a+1))) :
    HasVectorPerverseTruncations Ω m (characterOrderLevel ι ψ (a+1)) :=
  hasVectorPerverseTruncations_of_flatScalarExtension Ω m (characterOrderLevelScalar ι ψ (a+1))
    (characterOrderLevelScalar_flat ι ψ a) (by simpa using hi.pow (a+1)) finite

/-- It suffices at every order level to test the rank-one residue sheaf
on connected finite étale covers of odd degree, in degrees 1 through e−2. -/
theorem characterOrderLevel_perverseTruncations_of_residueCovers
    (finite : SmoothStratumResidueCoverFiniteness Ω m 2) (a : ℕ) :
    HasVectorPerverseTruncations Ω m (characterOrderLevel ι ψ (a+1)) :=
  characterOrderLevel_perverseTruncations_of_smoothDirectImages ι ψ Ω m hi a
    (smoothStratumHigherDirectImages_of_residueCovers Ω m 2 finite a)

/-- Regular alterations of normal proper models in dimensions 3 through m
supply the truncation triangles at all actual finite character-order levels. -/
theorem characterOrderLevel_perverseTruncations_of_regularAlterations
    (alt : ∀ {X : Scheme.{0}} [IsIntegral X] [IsNormal X] [IsNoetherian X] (π : X ⟶ (V))
      [IsProper π], 2 < topologicalKrullDim X → topologicalKrullDim X ≤ m → HasRegularAlteration X)
    (a : ℕ) : HasVectorPerverseTruncations Ω m (characterOrderLevel ι ψ (a+1)) := by
  apply characterOrderLevel_perverseTruncations_of_smoothDirectImages ι ψ Ω m hi a
  intro S _ _ j _ e _ L loc q _ _
  have : LocallyOfFiniteType (p) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : Smooth (j ≫ (p)) := SmoothOfRelativeDimension.smooth e _
  have : IsNormal (Spec (.of Ω)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal S := isNormal_of_smooth (j ≫ (p))
  exact lisseImage_primePower_of_residueLisse 2 a j q (fun r _ ↦
    smoothResidueImageDegree_lisse Ω (p) 2 m r
      (smoothResidueImageDegree_of_regularAlterations Ω (p) 2 hi m alt r)
      j e (vectorSmoothStratum_dimension_le Ω m j e)) L loc

/-- The finite character-order truncations in affine dimension at most two
are unconditional at every positive dyadic precision. -/
theorem characterOrderLevel_perverseTruncations_of_dimension_le_two (hm : m ≤ 2) (a : ℕ) :
    HasVectorPerverseTruncations Ω m (characterOrderLevel ι ψ (a+1)) :=
  characterOrderLevel_perverseTruncations_of_regularAlterations ι ψ Ω m hi
    (by intro X _ _ _ π _ high low
        exact (not_lt_of_ge (low.trans (by exact_mod_cast hm)) high).elim) a

end DimensionGrowth.Fourier
