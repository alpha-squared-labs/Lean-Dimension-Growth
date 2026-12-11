/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSurfaceProperSpecialization
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperHenselianApproximation
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.FiniteAlgebraization.FromCoherentCompletion

/-! From Grothendieck existence on complete Noetherian local rings to affine surface vanishing. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Algebraization Stacks.Cohomology.FormalFunctions
namespace DimensionGrowth

/-- Grothendieck existence for coherent modules over complete Noetherian local rings
suffices for specialization over arbitrary henselian local rings. -/
theorem fourierProperSpecialization_of_coherentExistence
    (existence : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
      [IsAdicComplete (IsLocalRing.maximalIdeal R) R] {Y : Scheme.{0}} (p : Y ⟶ Spec (.of R)) [IsProper p],
      letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
      (completionFunctor Y (baseIdealSheaf R (IsLocalRing.maximalIdeal R) p)).IsEquivalence) :
    ProperHenselianFiniteEtaleEquivalence.{0} := by
  apply properHenselianFiniteEtaleEquivalence_of_adicFiniteAlgebraAlgebraization
  intro R _ _ _ _ Y p hp
  exact adicFiniteAlgebraAlgebraization_of_isEquivalence R _ p (existence R p)

/-- Finite-algebra algebraization over complete Noetherian local rings gives
the full binary-power bound for affine surfaces over separably closed fields. -/
theorem fourierAffineSurface_binaryPowerBound_of_adicFiniteAlgebraAlgebraization
    (algebraize : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
      [IsAdicComplete (IsLocalRing.maximalIdeal R) R] {Y : Scheme.{0}} (p : Y ⟶ Spec (.of R)),
      IsProper p → AdicFiniteAlgebraAlgebraization R (IsLocalRing.maximalIdeal R) p)
    {k : Type} [Field k] [IsSepClosed k] [NeZero (2 : k)]
    {S : Scheme.{0}} [IsAffine S] (p : S ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (dim : topologicalKrullDim S ≤ 2) (a : ℕ) : FourierAnnihilatorBound S (2^a) 2 :=
  fourierAffineSurface_binaryPowerBound_of_properSpecialization
    (properHenselianFiniteEtaleEquivalence_of_adicFiniteAlgebraAlgebraization algebraize) p dim a

end DimensionGrowth
