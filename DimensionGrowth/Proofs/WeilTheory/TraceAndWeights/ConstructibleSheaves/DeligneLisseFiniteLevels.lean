/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.PadicCoefficientTower
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.Transition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.LisseFiniteLevels
import StacksFrontier.CategoryTheory.Sites.LocallyConstant.FiniteRingModuleUnderlyingAbelian
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.RestrictionOfScalarsNoncomm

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

/-- Every integral coefficient level of a lisse sheaf has finite locally
constant underlying sets on the bounded arithmetic site. -/
theorem lissePadicLevel_finiteLocallyConstant (F : LAdicSheaf B X ℓ) (hF : F.IsLisse) (n : ℕ) :
    Stacks.ConstantSheaf.IsFiniteLocallyConstant (J)
      ((sheafCompose (J) (forget (M))).obj (LAdicSheaf.padicLevel B X ℓ F n)) := by
  exact Stacks.ConstantSheaf.isFiniteLocallyConstant_forgetModule (J) (ZMod (ℓ ^ (n + 1)))
    (F.level n) (LAdicSheaf.isFiniteLocallyConstant_level_of_isLisse F hF n)

local instance (V : SmallEtale B X.obj X.property) : HasWeakSheafify ((J).over V) (M) :=
  letI := Stacks.ConstantSheaf.hasSheafify_over_moduleCat.{1,0,0,1} (J) ℤ_[ℓ] V
  inferInstance

/-- The integral module at every precision is locally constant with finitely generated
values. Restricting scalars through reduction preserves the finite trivializing modules. -/
theorem lissePadicLevel_finiteTypeLocallyConstant (F : LAdicSheaf.{0,1} B X ℓ) (hF : F.IsLisse) (n : ℕ) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant ℤ_[ℓ] (J) (LAdicSheaf.padicLevel B X ℓ F n) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  let Λ := ZMod (ℓ ^ (n+1))
  have : Finite Λ := inferInstanceAs (Finite (ZMod (ℓ ^ (n+1))))
  let res := ModuleCat.restrictScalars.{1} (PadicInt.toZModPow (p := ℓ) (n+1))
  apply isFiniteTypeLocallyConstant_restrictScalarsSheafNoncomm.{1,0,0,0,1} (PadicInt.toZModPow (p := ℓ) (n+1)) (J)
  · intro E fg
    have : Module.Finite Λ E := fg
    have : Finite E := Module.finite_of_finite Λ
    have : Finite (res.obj E) := inferInstanceAs (Finite E)
    exact Module.Finite.of_finite
  · intro U
    obtain ⟨I,V,g,cov,h⟩ := (LAdicSheaf.isFiniteLocallyConstant_level_of_isLisse F hF n).exists_finite_cover U
    refine ⟨I,V,g,cov,?_⟩
    intro a
    obtain ⟨E,fin,c⟩ := h a
    exact ⟨E, Module.Finite.of_finite, c⟩

/-- Every integral level of the actual coefficient diagram is killed by its precision.
This calculation takes place on the arithmetic site before choosing a small model. -/
theorem padicTower_level_annihilator (F : LAdicSheaf B X ℓ) (n : ℕ) :
    ℓ ^ (n + 1) • 𝟙 ((LAdicSheaf.padicTower B X ℓ F).obj (op n)) = 0 := by
  let T := sheafCompose (J) (ModuleCat.restrictScalars.{1} (PadicInt.toZModPow (p := ℓ) (n+1))) ⋙
    (SmallEtale.sheafEquiv B X.obj X.property (M)).functor
  have : (SmallEtale.sheafEquiv B X.obj X.property (M)).functor.Additive :=
    Functor.additive_of_preserves_binary_products _
  have : T.Additive := by
    dsimp only [T]
    apply Functor.additive_of_preserves_binary_products
  change ℓ ^ (n+1) • 𝟙 (T.obj (F.level n)) = 0
  rw [← T.map_id, ← T.map_nsmul, zmodSheaf_nsmul_id (J) (ℓ ^ (n+1)) (F.level n), T.map_zero]

end DimensionGrowth.Deligne
