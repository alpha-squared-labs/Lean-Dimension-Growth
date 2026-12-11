/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleBaseChangeCoefficientIso
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleBaseChangeDerivedIso
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.SmallEtaleBaseChangePasting
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChangeCoefficients
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChangeRectangle
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.BaseChangeCondition
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.SmallEtaleSheafBaseChange
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.SmallEtaleBaseChangePasting

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.EtaleBaseChange
open EndpointOrthogonality EtaleCompactSections DerivedComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] bigAdjoint coeffSheaf adjointPush
variable {S T X W : Scheme.{0}} (f : X ⟶ S) (g : T ⟶ S) (a : W ⟶ X) (b : W ⟶ T) (w : a ≫ f = b ≫ g)
local notation "Big" => AddCommGrpCat.{1}

/-- The ordinary small étale base-change mate agrees with the abelian input to the Stacks
bounded-below comparison. -/
theorem bigBaseChange_eq_stacks :
    smallEtaleSheafBaseChange Big g f b a w.symm = smallEtaleBaseChangeAb g f b a w.symm := by
  apply (mateEquiv (smallEtaleAdjunctionAb a) (smallEtaleAdjunctionAb g)).injective
  exact (mateEquiv_smallEtaleSheafBaseChange Big g f b a w.symm).trans
    ((mateEquiv_smallEtaleBaseChangeAb g f b a w.symm).symm)

variable {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "D" => forget₂ M AddCommGrpCat.{0} ⋙ AddCommGrpCat.uliftFunctor.{1,0}
local notation "liftAt" Z:arg => sheafCompose (Scheme.smallEtaleTopology Z) (D)

/-- Invertibility of the Stacks bounded-below derived base change on the lifted coefficient
sheaf implies invertibility of the project's original module morphism in each degree. -/
theorem higher_isIso_of_stacksPlus (F : Sheaf X.smallEtaleTopology M)
    (h : IsIso ((smallEtaleDerivedBaseChangeAb g f b a w.symm).app
      ((DerivedCategory.Plus.singleFunctor _ 0).obj ((liftAt X).obj F)))) (q : ℕ) :
    IsIso (higher f g a b w F q) := by
  apply (higher_isIso_iff_forgetLift f g a b w F q).2
  have := Stacks.Cohomology.BaseChange.exactUnit_isIso (smallEtalePullbackAb g)
  change IsIso ((deriveSquare (T := smallEtalePushforwardAb f) (B := smallEtalePushforwardAb b)
    (V := smallEtalePullbackAb g) (U := smallEtalePullbackAb a)
    (smallEtaleSheafBaseChange Big g f b a w.symm) q).app ((liftAt X).obj F))
  rw [bigBaseChange_eq_stacks f g a b w]
  exact deriveSquare_isIso_of_derived (smallEtalePushforwardAb f) (smallEtalePullbackAb g)
    (smallEtalePullbackAb a) (smallEtalePushforwardAb b) (smallEtaleBaseChangeAb g f b a w.symm)
    (asIso (smallEtalePullbackAb g).rightDerivedFunctorPlusUnith) ((liftAt X).obj F) h q
end DimensionGrowth.EtaleBaseChange
