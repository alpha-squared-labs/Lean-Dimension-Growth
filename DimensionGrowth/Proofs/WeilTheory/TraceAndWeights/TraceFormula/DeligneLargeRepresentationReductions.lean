/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneCoefficientReductions
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationSheaf
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.PadicCoefficientTower
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PadicTowerExactSequences
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationLevelPowExact

/-! Flat finite levels of the original representation give the first integral reduction sequences. -/

public noncomputable section
open Matrix CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Opposite
open Stacks.EtaleCohomology CategoryTheory.LAdicTower CategoryTheory.Abelian
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] moduleCat_hasLimitsOfSize

variable (B : BigEtaleSite.{0}) (X : B.Scheme) (ℓ : ℕ)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property)
    (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [IsNoetherian X.obj] [Fact ℓ.Prime]


variable [ConnectedSpace X.obj] (x : GeometricPoint X.obj) {r : ℕ}
  (ρ : EtaleFundamentalGroup X.obj x →* GL (Fin r) ℚ_[ℓ]) (hρ : Continuous ρ)

/-- Adjacent precisions for the chosen integral lattice of a rational representation
give the first short exact reduction sequences on the original Stacks tower. -/
theorem representationPadicTower_firstReductions :
    HasFirstCoefficientReductions ℓ (LAdicSheaf.padicTower B X ℓ (LAdicSheaf.representationSheaf B X x ρ hρ)) := by
  let F := LAdicSheaf.representationSheaf B X x ρ hρ
  exact firstCoefficientReductions_of_strict ℓ _ (LAdicSheaf.padicTower_isStrict B X ℓ F)
    (LAdicSheaf.powExact_padicTower B X ℓ F (powExact_etaleLevel_representationLAdicSheaf B X x
      (integralModel ρ hρ) (continuous_integralModel ρ hρ)))

end DimensionGrowth.Deligne
