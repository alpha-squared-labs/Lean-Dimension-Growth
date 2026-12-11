/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonOpenBinaryPairing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationLevelPairingPerfect
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleRestrictScalarsCohomology
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-! Ordinary cohomology of the contragredient integral lattice computes the
right hand Ext group of Poincaré duality. The coefficient pairing is valid
without any properness assumption on the scheme. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections Matrix
open AlgebraicGeometry.Scheme AlgebraicGeometry.SmallEtale Stacks.Frobenius
namespace DimensionGrowth.BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory Sheaf.braidedCategory isMonoidal_W_etaleModules
  moduleCat_hasLimitsOfSize etaleModules_AB5OfSize etaleModules_preservesFilteredColimits_forget
  AlgebraicGeometry.moduleCat_preservesColimits_tensorLeft AlgebraicGeometry.moduleCat_preservesColimits_tensorRight
  ObjectProperty.IsConservativeFamilyOfPoints.moduleCat_preservesColimits_tensorLeft
  ObjectProperty.IsConservativeFamilyOfPoints.moduleCat_preservesColimits_tensorRight
set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance compactDualHasExt (Y : Scheme.{0}) : HasExt.{1} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{1}) :=
  Marmon.complementBinaryHasExt Y
local instance compactDualHasSheafify (Y : Scheme.{0}) : HasSheafify Y.smallEtaleTopology AddCommGrpCat.{1} :=
  Marmon.complementBinaryHasSheafify Y

variable {X : Scheme.{0}} {N : ℕ}
local notation "Λ" => ZMod N
local notation "line" U:arg => constantModuleSheaf (Λ) (Scheme.smallEtaleTopology U)

theorem ordinaryExt_dualCoefficients (F G : EtaleModules.{0,0} (Λ) X) [ExactPairing F G] (q : ℕ) :
    Nonempty (Ext F (line X) q ≃+ Sheaf.H.{1} ((etaleModuleUnderlyingAbelian X (Λ)).obj G) q) := by
  let b := tensorRightAdjunction F G
  let : ExactPairing G F := BraidedCategory.exactPairing_swap F G
  let c := tensorRightAdjunction G F
  have : PreservesLimitsOfSize.{0,0} (tensorRight F) := c.rightAdjoint_preservesLimits
  have : PreservesLimitsOfSize.{0,0} (tensorRight G) := b.rightAdjoint_preservesLimits
  have : PreservesColimitsOfSize.{0,0} (tensorRight F) := b.leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{0,0} (tensorRight G) := c.leftAdjoint_preservesColimits
  have : PreservesFiniteLimits (tensorRight F) := PreservesLimitsOfSize.preservesFiniteLimits _
  have : PreservesFiniteLimits (tensorRight G) := PreservesLimitsOfSize.preservesFiniteLimits _
  have : PreservesFiniteColimits (tensorRight F) := PreservesColimitsOfSize.preservesFiniteColimits _
  have : PreservesFiniteColimits (tensorRight G) := PreservesColimitsOfSize.preservesFiniteColimits _
  have : (tensorRight F).Additive := Functor.additive_of_preserves_binary_products _
  have : (tensorRight G).Additive := Functor.additive_of_preserves_binary_products _
  let pre := AddEquiv.ofBijective ((Ext.mk₀ (λ_ F).inv).precomp (line X) (zero_add q))
    (Stacks.ExtAdjunction.precomp_mk₀_bijective_of_isIso _ q)
  let post := AddEquiv.ofBijective ((Ext.mk₀ (λ_ G).inv).postcomp (line X) (add_zero q))
    (Stacks.ExtAdjunction.postcomp_mk₀_bijective_of_isIso _ q)
  let adj := AddEquiv.ofBijective (Stacks.ExtAdjunction.extMap b (line X) (line X) q)
    (Stacks.ExtAdjunction.extMap_bijective b _ _ q)
  exact ⟨((post.trans adj).trans pre).symm.trans (extConstantAddEquivSheafH X G q)⟩

end DimensionGrowth.BettiPhaseGraph
