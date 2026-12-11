/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportTowerExcision
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.HomologySequence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportFrobeniusRestrictScalars

/-! Bounded-below triangulated model for the actual finite-field
geometric compact-support cohomology functor, natural in the coefficients. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable (R : Type) [CommRing R] {k : Type} [Field k] [Fintype k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f)) (K : Type) [Field K] [Algebra k K]
local notation "E" => etaleModuleExtensionByZero.{0,0} R j.immersion
local notation "I" => etaleModuleInverseImage.{0,0} R (fieldBaseChangeProj (Over.mk j.toBase) K)
local notation "D" => etaleModuleDerivedDirectImage.{0,0} R
  (pullback.snd (Over.mk j.toBase).hom (specAlgebraMap k K)) ⋙ etaleModuleDerivedGlobalSections.{0,0} R (Spec (.of K))

abbrev arithmeticCompactDerived :
    DerivedCategory.Plus (EtaleModules.{0,0} R X) ⥤ DerivedCategory.Plus (ModuleCat.{1} R) :=
  (E).mapDerivedCategoryPlus ⋙ (I).mapDerivedCategoryPlus ⋙ (D)

def arithmeticCompactSingleIso (q : ℤ) :
    singleHomology (arithmeticCompactDerived R f j K) q ≅ compactSupportSheafCohomology R f j K q := by
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} R) q
  let a := Functor.isoWhiskerRight (Functor.mapDerivedCategoryPlusQIso (E)) ((I).mapDerivedCategoryPlus ⋙ (D) ⋙ H)
  let b := Functor.isoWhiskerLeft (E).mapCochainComplexPlus (Functor.isoWhiskerRight
    (Functor.mapDerivedCategoryPlusQIso (I)) ((D) ⋙ H))
  exact Functor.isoWhiskerLeft (singlePlus _) (a ≪≫ b)

end DimensionGrowth.BettiPhaseGraph
