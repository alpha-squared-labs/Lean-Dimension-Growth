/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzFiniteDirectImageLisse
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.RightDerivedConstantUnitBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesCtfPullback
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.CoefficientHypotheses

/-! Proper base change at every cyclic precision on the lisse open of the pencil. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.ConstantSheaf Stacks.EtaleCohomology
namespace DimensionGrowth.Katz
attribute [local instance] moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y X' Y' : Scheme.{0}} (f : X ⟶ Y) [IsProper f] (g : Y' ⟶ Y)
  (g' : X' ⟶ X) (f' : X' ⟶ Y') (sq : IsPullback g' f' f g) (m : ℕ) [NeZero m] (i : ℕ)
local notation "Λ" => ZMod m
local notation "A" => AddCommGrpCat.{1}
local notation "M" => ModuleCat.{1} (Λ)
local notation "cyclic" h:arg Z:arg => ((etaleModuleDirectImage.{0,0} (Λ) h).rightDerived i).obj
  ((constantSheaf (Scheme.smallEtaleTopology Z) (M)).obj (ModuleCat.of (Λ) (ULift.{1} (Λ))))

/-- Stacks 095T for the original constant cyclic module, including composite moduli. -/
def cyclicProperBaseChangeIso :
    (etaleModuleInverseImage.{0,0} (Λ) g).obj (cyclic f X) ≅ cyclic f' X' := by
  let C := AddCommGrpCat.of (ULift.{1} (Λ))
  have : Finite C := inferInstanceAs (Finite (ULift.{1} (Λ)))
  have tors := Stacks.Torsion.torsionSheafProperty_constantSheaf X.smallEtaleTopology C
  apply (Stacks.ArtinSchreier.etaleModuleForgetZModFullyFaithful Y' m).preimageIso
  exact ((etaleModuleForgetInverseImageIso.{0,0} (Λ) g).app _).symm ≪≫
    (etaleAbelianInverseImage.{0,0} g).mapIso (cyclicDirectImageForgetIso f m i) ≪≫
    rightDerivedDirectImageProperBaseChangeIso f g g' f' sq _ tors i ≪≫
    ((etaleAbelianDirectImage.{0,0} f').rightDerived i).mapIso ((etaleAbelianInverseImageConstantIso.{0,0} g').app C) ≪≫
    (cyclicDirectImageForgetIso f' m i).symm

local instance (Z : Scheme.{0}) (W : Z.Etale) (R : Type) [Ring R] :
    HasWeakSheafify (Z.smallEtaleTopology.over W) (ModuleCat.{1} R) :=
  letI := hasSheafify_over_moduleCat.{1,0,0,1} Z.smallEtaleTopology R W
  inferInstance

/-- Transport the full-site local trivializations along any parameter map. -/
theorem finiteTypeLisse_inverseImage (R : Type) [CommRing R] (F : EtaleModules.{0,0} R Y)
    (lisse : IsFiniteTypeLocallyConstant.{1,0,1,0} R Y.smallEtaleTopology F) :
    IsFiniteTypeLocallyConstant.{1,0,1,0} R Y'.smallEtaleTopology ((etaleModuleInverseImage.{0,0} R g).obj F) := by
  let B := BigEtaleSite.ofSet ({Y',Y} : Set Scheme.{0})
  let V := B.obj Y' (BigEtaleSite.contains_ofSet _ (Set.mem_insert _ _))
  let W := B.obj Y (BigEtaleSite.contains_ofSet _ (Set.mem_insert_of_mem _ (Set.mem_singleton Y)))
  let h : V ⟶ W := ObjectProperty.homMk g
  have := SmallEtale.hasWeakSheafify_over_moduleCat.{0,0,0} B R V
  have := SmallEtale.hasWeakSheafify_over_moduleCat.{0,0,0} B R W
  have hf := (SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_inverse_iff B W R F).mpr lisse
  apply (SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_inverse_iff B V R _).mp
  exact isFiniteTypeLocallyConstant_congr _ _ (etaleModulesToSmallEtalePullbackIso B R h F).symm
    (isFiniteTypeLocallyConstant_smallEtaleSheafPullback.{1,0,0} B R h _ hf)

end DimensionGrowth.Katz
