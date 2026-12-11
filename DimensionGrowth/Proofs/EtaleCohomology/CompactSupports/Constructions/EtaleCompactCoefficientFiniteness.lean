/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactDerivedComparison
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactFinitenessTheorem
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.QuasiFiniteConstructible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperCohomologyExtComparison

/-! The bounded-below part of Stacks 0GLH applied to a single constructible torsion sheaf. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

/-- For a single constructible torsion sheaf, all degrees of derived compact
cohomology are finitely generated over the coefficient ring under 0GLH. -/
theorem moduleFinite_compactSingle_of_stacks0GLH {k : Type} [Field k] [IsAlgClosed k]
    {R : Type} [CommRing R] [IsNoetherianRing R] (fin : CompactFinitenessBoundedBelow R)
    (B : BigEtaleSite.{0}) (X : B.Scheme) (f : X.obj ⟶ Spec (.of k))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] (j : CompactificationOf (Over.mk f))
    (F : EtaleModules.{0,0} R X.obj) (hc : IsBigSiteConstructibleEtaleModule B X R F)
    (ht : isTorsionPlus.{0,0} R X.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) (i : ℤ) :
    Module.Finite R ((compactlySupportedCohomologyGroup.{0,0} k f j R i).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) := by
  apply fin B X f j _ _ i
  intro a
  refine ⟨?_, ht a⟩
  rcases lt_trichotomy a 0 with h | rfl | h
  · exact isConstructibleEtaleModule_of_isZero B R X (DerivedCategory.Plus.isZero_homology_of_isGE _ 0 a h)
  · exact IsBigSiteConstructibleEtaleModule.of_iso B R
      ((DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso 0).app F).symm hc
  · exact isConstructibleEtaleModule_of_isZero B R X (DerivedCategory.Plus.isZero_homology_of_isLE _ 0 a h)

end DimensionGrowth.EtaleBaseChange
