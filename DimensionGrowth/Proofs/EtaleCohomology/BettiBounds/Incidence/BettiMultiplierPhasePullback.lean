/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierCharacterSheaf
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiConstructibleCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiZeroMultiplier
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointCharacterPullback

/-! The affine-line kernel in multiplier integration is the pullback model
of the project's finite character sheaf on every affine phase scheme. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open ArtinSchreierTwist EtaleCompactSections EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {L R : Type} [Field L] [Fintype L] [CommRing R] [Finite R]
    (χ : AddChar L R) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin L)).obj (Stacks.ArtinSchreier.cover L (Polynomial L) X))
local notation "liftMod" T:arg => sheafCompose (Scheme.smallEtaleTopology T) (ModuleCat.uliftFunctor.{1,0} R)
local notation "line" => Spec (CommRingCat.of (Polynomial L))
local notation "smallLine" => characterSheaf (X : Polynomial L) (finiteEtale_fibre L (Polynomial L) X).1 χ
local notation "kernel" => affineLineArtinSchreierSheaf L R χ B o

/-- The universal character at the origin, with the same base lift as the
Fourier kernel used in the equation multiplier. -/
theorem multiplierAffineLineCharacterIso : Nonempty ((liftMod (line)).obj (smallLine) ≅ kernel) := by
  have : IsNormal (line) := isNormal_spec_of_isIntegrallyClosed (Polynomial L)
  exact multiplierCharacterSheafIso X χ B (schemeSizeBelow_spec_polynomial L B)
    (finiteEtale_fibre L (Polynomial L) X).1 (affineLineOrigin L) o

variable {A : Type} [CommRing A] [Algebra L A] (r : A)
local notation "baseScheme" => Spec (CommRingCat.of A)
local notation "f" => multiplierConstantMap (F := L) r

/-- At any phase, including on a disconnected, nonreduced or empty scheme,
the lifted weighted-deck-image sheaf is the pullback of the multiplier kernel. -/
theorem multiplierPhaseCharacterIso (et : Algebra.Etale A (Cover L r)) :
    Nonempty ((liftMod (baseScheme)).obj (characterSheaf r et χ) ≅
      (etaleModuleInverseImage.{0,0} R (f)).obj (kernel)) := by
  let φ := eval₂RingHom (algebraMap L A) r
  let P := arithmeticPullback (f) (ModuleCat.{0} R)
  have phase : Nonempty (P.obj (smallLine) ≅ characterSheaf r et χ) := by
    cases subsingleton_or_nontrivial A with
    | inr h =>
      exact ⟨EndpointOrthogonality.characterPullback χ φ (fun c ↦ eval₂_C ..) X r (eval₂_X ..)⟩
    | inl h =>
      have : IsEmpty (baseScheme) := inferInstanceAs (IsEmpty (PrimeSpectrum A))
      have zero (G : Sheaf (baseScheme).smallEtaleTopology (ModuleCat.{0} R)) : IsZero G :=
        geometricStalks_conservative.isZero_iff.mpr (fun x ↦ isEmptyElim x)
      exact ⟨(zero _).iso (zero _)⟩
  obtain ⟨a⟩ := phase
  obtain ⟨b⟩ := multiplierAffineLineCharacterIso χ B o
  exact ⟨(liftMod (baseScheme)).mapIso a.symm ≪≫ ((liftedModuleInverseImage R (f)).app (smallLine)).symm ≪≫
    (etaleModuleInverseImage.{0,0} R (f)).mapIso b⟩

end DimensionGrowth.BettiPhaseGraph
