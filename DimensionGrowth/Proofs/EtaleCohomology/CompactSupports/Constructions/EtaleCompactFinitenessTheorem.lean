/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.QuasiFiniteConstructible
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompactSupportFinitenessAlgClosed

/-! Stacks 0GLH for bounded-below constructible torsion complexes on separated
finite-type schemes over an algebraically closed field. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
namespace DimensionGrowth.EtaleBaseChange
attribute [local instance] HasDerivedCategory.standard

/-- Stacks, Lemma 63.15.1 (0GLH), bounded-below part at a fixed coefficient
ring. The scheme and compactification here are the inputs of the Stacks theorem. -/
@[expose] def CompactFinitenessBoundedBelow (R : Type) [CommRing R] : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] (B : BigEtaleSite.{0}) (X : B.Scheme)
    (f : X.obj ⟶ Spec (.of k)) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (j : CompactificationOf (Over.mk f)) (K : DerivedCategory.Plus (EtaleModules.{0,0} R X.obj)),
    (∀ a : ℤ, IsBigSiteConstructibleEtaleModule B X R ((DerivedCategory.Plus.homologyFunctor _ a).obj K) ∧
      IsTorsionEtaleModule R X.obj ((DerivedCategory.Plus.homologyFunctor _ a).obj K)) →
    ∀ i : ℤ, Module.Finite R ((compactlySupportedCohomologyGroup.{0,0} k f j R i).obj K)

/-- All cohomology groups with compact support are finite modules over the
Noetherian coefficient ring under the bounded-below hypotheses of Stacks 0GLH. -/
theorem compactFinitenessBoundedBelow_proved (R : Type) [CommRing R] [IsNoetherianRing R] :
    CompactFinitenessBoundedBelow R := by
  intro k _ _ B X f _ _ _ j
  exact (module_finite_compactlySupportedCohomologyGroup_of_isConstructible B X f j R).1

end DimensionGrowth.EtaleBaseChange
