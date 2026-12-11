/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneSmallCoefficientTower
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneLisseFiniteLevels
import StacksFrontier.CategoryTheory.Sites.LocallyConstant.DenseSubsite

/-! Descent of the finite levels and transition maps of an actual lisse ℓ-adic sheaf. -/

public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology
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

local notation "M" => ModuleCat.{1} ℤ_[ℓ]
local notation "J" => SmallEtale.topology B X.obj X.property

/-- The Stacks tower of a lisse sheaf on a Noetherian scheme admits a small
integral model as a diagram, including the original transition maps. -/
theorem lissePadicTower_descends (F : LAdicSheaf B X ℓ) (hF : F.IsLisse) :
    ∃ E : ℕᵒᵖ ⥤ Sheaf X.obj.smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ]),
      Nonempty (E ⋙ sheafCompose _ (ModuleCat.uliftFunctor.{1,0} ℤ_[ℓ]) ≅
        LAdicSheaf.padicTower B X ℓ F) := by
  apply finiteLocallyConstantModuleTower_descends
  intro i
  let e := SmallEtale.sheafEquiv B X.obj X.property (M)
  let N := LAdicSheaf.padicLevel B X ℓ F i.unop
  have hN := lissePadicLevel_finiteLocallyConstant B X ℓ F hF i.unop
  exact (SmallEtale.isFiniteLocallyConstant_iff_toEtaleSite B X.obj X.property _).mpr
    (Stacks.ConstantSheaf.isFiniteLocallyConstant_congr _ ((sheafCompose (J) (forget (M))).mapIso
      (e.unitIso.app N)) (hF := hN))

end DimensionGrowth.Deligne
