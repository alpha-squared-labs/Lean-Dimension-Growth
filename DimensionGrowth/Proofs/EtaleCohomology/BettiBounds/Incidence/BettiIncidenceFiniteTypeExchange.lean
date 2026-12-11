/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.BaseChangeOverField
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.BaseChangeOverFieldFunctionField
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.FirstFailureDiagramNormalization
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.SmoothLimitBaseChangeHolds
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.SmoothLimitBaseChangeReduction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.OpenImmersionProductSquareRestriction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.BaseChangeOverFieldDegreeZero

/-! The finite-type case of Stacks 0F1I needed by the coefficient projection
formula. On the intercept chart the scheme and the finite covers of its
affine opens are all of finite type over the field. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology Stacks.EtaleCohomology.BaseChangeOverField
namespace DimensionGrowth.BettiIncidenceBaseChange
attribute [local instance] HasDerivedCategory.standard
universe u

theorem finiteTypeDerivedBaseChange (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) [LocallyOfFiniteType sX] [QuasiCompact sX] (n : ℤ)
    (hn : IsUnit (n : K)) : DerivedBaseChangeHolds sX n := by
  let φ := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  have : LocallyOfFiniteType ((pullback φ sX).nilradical.subschemeι ≫ pullback.fst φ sX) := inferInstance
  have : QuasiCompact ((pullback φ sX).nilradical.subschemeι ≫ pullback.fst φ sX) := inferInstance
  have hn' : IsUnit (n : AlgebraicClosure K) := by simpa using hn.map (algebraMap K (AlgebraicClosure K))
  exact derivedBaseChangeHolds_of_reduction_of_locallyOfFiniteType K sX smoothLimitBaseChange_holds
    FirstFailureDiagram.normalFailureDiagram_of_firstFailure n hn
    (FunctionFieldLimit.functionFieldBaseChange_of_quasiCompact (AlgebraicClosure K) _ n hn')

end DimensionGrowth.BettiIncidenceBaseChange
