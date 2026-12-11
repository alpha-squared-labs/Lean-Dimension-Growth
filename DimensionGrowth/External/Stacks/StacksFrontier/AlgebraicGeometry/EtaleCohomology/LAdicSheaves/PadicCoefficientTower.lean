/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.CompactlySupportedCohomology

/-! The tower of finite levels over the fixed integral coefficient ring. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SmallEtale

universe u

namespace Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [IsNoetherian X.obj] [Fact ℓ.Prime]

/-- **The tower of levels `n ↦ Fₙ`** of an ℓ-adic sheaf, as sheaves of `ℤ_ℓ`-modules on Mathlib's
small étale site of `X`, with the transition maps of `F`. -/
public def LAdicSheaf.padicTower (F : LAdicSheaf B X ℓ) :
    ℕᵒᵖ ⥤ EtaleModules.{u, 0} ℤ_[ℓ] X.obj :=
  Functor.ofOpSequence
    (X := fun n => (SmallEtale.sheafEquiv B X.obj X.property (ModuleCat.{u + 1} ℤ_[ℓ])).functor.obj
      (LAdicSheaf.padicLevel B X ℓ F n))
    (fun n => (SmallEtale.sheafEquiv B X.obj X.property (ModuleCat.{u + 1} ℤ_[ℓ])).functor.map
      (LAdicSheaf.padicTransition B X ℓ F n))

/-- The map of the tower of levels from `n + 1` to `n` is the transition map of `F`. -/
public theorem LAdicSheaf.padicTower_map_succ (F : LAdicSheaf B X ℓ) (n : ℕ) :
    (LAdicSheaf.padicTower B X ℓ F).map (homOfLE (n.le_add_right 1)).op =
      (SmallEtale.sheafEquiv B X.obj X.property (ModuleCat.{u + 1} ℤ_[ℓ])).functor.map
        (LAdicSheaf.padicTransition B X ℓ F n) :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

end Stacks.EtaleCohomology

end
