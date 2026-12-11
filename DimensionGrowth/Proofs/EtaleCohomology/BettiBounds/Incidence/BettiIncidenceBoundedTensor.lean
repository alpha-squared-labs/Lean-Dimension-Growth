/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceFiniteTypeExchange
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleCoefficientsCoefficientProjection
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleCoefficientsTorAmplitude

/-! Stacks 0F1N on the finite-type diagrams needed by incidence. For the
bounded-below reduction of 0F1J, finite morphisms over affine opens again
give finite-type spaces, so finite-type derived base change suffices. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.EtaleCohomology.EtaleCoefficients
namespace DimensionGrowth.BettiIncidenceBaseChange
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 50000
set_option synthInstance.maxHeartbeats 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

theorem boundedFiniteTypeTensorBaseChange (K : Type u) [Field K] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : K)) {X X' Y S' T : Scheme.{u}} (πX : X ⟶ Spec (.of K))
    (πS : S' ⟶ Spec (.of K)) (p : X' ⟶ X) (f' : X' ⟶ S') (h : Y ⟶ X') (e : Y ⟶ T)
    (g : T ⟶ S') [LocallyOfFiniteType πX] [QuasiCompact πX] [QuasiCompact g] [QuasiSeparated g]
    (hX' : IsPullback p f' πX πS) (hY : IsPullback h e f' g)
    (E : DerivedModules (ULift.{u+1} (ZMod n)) X) (F : DerivedModules (ULift.{u+1} (ZMod n)) T)
    (a c : ℤ) (he : HasTorAmplitudeGE (ULift.{u+1} (ZMod n)) E a) (hf : F.IsGE c) :
    IsIso (tensorBaseChangeMap (ULift.{u+1} (ZMod n)) f' g h e hY.w ((Stacks.EtaleCohomology.EtaleCoefficients.pullback (ULift.{u+1} (ZMod n)) p).obj E) F) := by
  have hn' : IsUnit (((n : ℤ) : K)) := by exact_mod_cast hn
  refine isIso_tensorBaseChangeMap_zmod_of_derivedBaseChangeHolds πX πS p f' hX' g h e hY n
    (finiteTypeDerivedBaseChange K πX n hn') ?_ E a he F c hf
  intro U Z ιU hi hU π hπ
  have : LocallyOfFiniteType ιU := locallyOfFiniteType_of_isOpenImmersion _
  have : LocallyOfFiniteType π := ((AlgebraicGeometry.IsFinite.iff_isIntegralHom_and_locallyOfFiniteType π).1 hπ).2
  have : LocallyOfFiniteType (ιU ≫ πX) := MorphismProperty.comp_mem _ _ _ ‹_› ‹_›
  have : LocallyOfFiniteType (π ≫ ιU ≫ πX) := MorphismProperty.comp_mem _ _ _ ‹_› ‹_›
  have : QuasiCompact (ιU ≫ πX) := quasiCompact_of_compactSpace _
  exact finiteTypeDerivedBaseChange K (π ≫ ιU ≫ πX) n hn'

end DimensionGrowth.BettiIncidenceBaseChange
