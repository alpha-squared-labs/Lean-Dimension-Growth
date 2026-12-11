/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBoundedTensor
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.TensorBaseChangeFiniteType

/-! Stacks 0F1N on the finite-type diagrams needed by incidence. For the
bounded-below reduction of 0F1J, finite morphisms over affine opens again
give finite-type spaces, so finite-type derived base change suffices. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Stacks.EtaleCohomology.EtaleCoefficients
namespace DimensionGrowth.BettiIncidenceBaseChange
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 50000
set_option synthInstance.maxHeartbeats 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

theorem finiteTypeTensorBaseChange (K : Type u) [Field K] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : K)) {X X' Y S' T : Scheme.{u}} (πX : X ⟶ Spec (.of K))
    (πS : S' ⟶ Spec (.of K)) (p : X' ⟶ X) (f' : X' ⟶ S') (h : Y ⟶ X') (e : Y ⟶ T)
    (g : T ⟶ S') [LocallyOfFiniteType πX] [QuasiCompact πX] [LocallyOfFiniteType πS]
    [QuasiCompact πS] [LocallyOfFiniteType (g ≫ πS)] [QuasiCompact (g ≫ πS)]
    (hX' : IsPullback p f' πX πS) (hY : IsPullback h e f' g)
    (E : DerivedModules (ULift.{u+1} (ZMod n)) X) (F : DerivedModules (ULift.{u+1} (ZMod n)) T) :
    IsIso (tensorBaseChangeMap (ULift.{u+1} (ZMod n)) f' g h e hY.w ((Stacks.EtaleCohomology.EtaleCoefficients.pullback (ULift.{u+1} (ZMod n)) p).obj E) F) := by
  have : QuasiCompact g := quasiCompact_of_finiteType K (g ≫ πS) πS g
  have : QuasiSeparated g := quasiSeparated_of_finiteType K (g ≫ πS) g
  refine isIso_tensorBaseChangeMap_of_finiteType_of_isGE K n πX πS p f' h e g hX' hY ?_ E F
  intro E F a b c _ he hf
  exact boundedFiniteTypeTensorBaseChange K n hn πX πS p f' h e g hX' hY E F a c he hf

end DimensionGrowth.BettiIncidenceBaseChange
