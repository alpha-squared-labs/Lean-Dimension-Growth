/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionGysin
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModuleTensor.InverseImageMonoidal
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModuleTensor.Flat
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PunctualSectionsCompactSupport

/-! Twist the smooth-divisor class by the actual mod-two coefficient sheaf.
Every sheaf of vector spaces is tensor-flat. The projection formula used
for the closed immersion follows by restriction to the section and its
open complement. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "R" => ZMod 2
local notation "M" Y:arg => EtaleModules.{0,0} (ZMod 2) Y
local notation "I" f:arg => etaleModuleInverseImage.{0,0} R f
local notation "D" f:arg => etaleModuleDirectImage.{0,0} R f
local instance (Y : Scheme.{0}) : HasSheafify Y.smallEtaleTopology (ModuleCat.{1} R) := hasSheafifyEtale Y R
local instance (Y : Scheme.{0}) : MonoidalCategory (M Y) := etaleModuleMonoidalCategory.{0,0} R Y
local instance (Y : Scheme.{0}) : BraidedCategory (M Y) := etaleModuleBraidedCategory.{0,0} R Y
variable {X Z V : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (j : V ⟶ X) [IsOpenImmersion j]
  (ranges : Set.range j.base = (Set.range i.base)ᶜ)

/-- All étale sheaves of vector spaces over the residue field are flat,
including representations of arbitrary finite rank. -/
theorem binary_etale_flat (F : M X) : IsFlatEtaleModule F := by
  let S := presheafToSheaf X.smallEtaleTopology (ModuleCat.{1} R)
  let e := asIso ((sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{1} R)).counit.app F)
  exact IsFlatEtaleModule.of_iso e (isFlatEtaleModule_presheafToSheaf_obj F.obj)

def binaryUnitIso (Y : Scheme.{0}) : unitSheaf (X := Y) 2 ≅ 𝟙_ (M Y) := by
  let := isMonoidal_W_smallEtale_module.{0,0} R Y
  let S := presheafToSheaf Y.smallEtaleTopology (ModuleCat.{1} R)
  exact (Functor.Monoidal.εIso S).symm

include ranges in
/-- The sheaf supported on the smooth section, tensored by the ambient
coefficients, is the direct image of their actual restriction. -/
def binaryClosedTensorIso (F : M X) :
    (D i).obj (unitSheaf (X := Z) 2) ⊗ F ≅ (D i).obj ((I i).obj F) := by
  let U := unitSheaf (X := Z) 2
  let A := (D i).obj U
  let B := A ⊗ F
  have z := (isZero_etaleModuleRestriction_etaleModuleDirectImage R i j ranges U).of_iso
    ((etaleModuleInverseImageRestrictionIso R j).app A)
  have zB : IsZero ((I j).obj B) := ((tensorRight ((I j).obj F)).map_isZero z).of_iso
    (etaleModuleInverseImageTensorIso R j A F)
  have := isIso_closedPart_unit_of_isZero_inverseImage R j i ranges B zB
  let ff := etaleModuleDirectImageFullyFaithful.{0,0} R i
  have := ff.full
  have := ff.faithful
  let c := asIso ((etaleModuleInverseImageAdj.{0,0} R i).counit.app U)
  let a := etaleModuleInverseImageTensorIso R i A F ≪≫
    (tensorRight ((I i).obj F)).mapIso (c ≪≫ binaryUnitIso Z) ≪≫ λ_ ((I i).obj F)
  exact asIso ((etaleModuleInverseImageAdj.{0,0} R i).unit.app B) ≪≫ (D i).mapIso a

include ranges in
/-- Tensoring a degree-two class of the constant sheaf gives the class
with coefficients in `F`, from the direct image of `F|Z` to `F[2]`. -/
def binaryTwistedClass (F : M X) (γ : Ext ((D i).obj (unitSheaf (X := Z) 2)) (unitSheaf (X := X) 2) 2) :
    Ext ((D i).obj ((I i).obj F)) F 2 := by
  let T := tensorRight F
  have flat := (binary_etale_flat F).preservesFiniteLimits_tensorRight
  let a := binaryClosedTensorIso i j ranges F
  let b := T.mapIso (binaryUnitIso X) ≪≫ λ_ F
  exact ((Ext.mk₀ a.inv).comp (γ.mapExactFunctor T) (zero_add 2)).comp (Ext.mk₀ b.hom) (add_zero 2)

end DimensionGrowth.BettiPhaseGraph.GenericFlag
