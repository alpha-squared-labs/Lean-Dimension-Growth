/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiConstructibleCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.FiniteEtaleAdjunction
import Mathlib.CategoryTheory.Adjunction.Restrict

/-! Finite étale ambidexterity for the small coefficient modules used in
the geometric rank tower. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.EtaleBaseChange
open EtaleCompactSections BettiPhaseGraph
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] [Etale f] (R : Type) [CommRing R]

/-- Stacks 03S7 on the original coefficient universe. Direct image is
computed sectionwise, and inverse image commutes with the full embedding. -/
def finiteEtaleSmallDirectImageAdj :
    push f R ⊣ arithmeticPullback f (ModuleCat.{0} R) := by
  let U := ModuleCat.uliftFunctor.{1,0} R
  let u := Functor.FullyFaithful.ofFullyFaithful U
  exact (etaleModuleDirectImageInverseImageAdj.{0,0} R f).restrictFullyFaithful
    (fullyFaithfulSheafCompose X.smallEtaleTopology u)
    (fullyFaithfulSheafCompose Y.smallEtaleTopology u)
    (Iso.refl _) (liftedModuleInverseImage R f)

end DimensionGrowth.EtaleBaseChange
