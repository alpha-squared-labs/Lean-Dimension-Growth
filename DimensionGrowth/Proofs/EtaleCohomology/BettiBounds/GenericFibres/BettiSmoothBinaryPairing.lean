/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.Exactness
public import StacksFrontier.AlgebraicGeometry.Flatness.Flattening.Compactifications
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleDerivedFunctors
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleGlobalSectionsUnit
public import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.WayOutPairing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.TopCohomologyCount
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonBinaryCore
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonGeometricTopCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.GoodTraceExistence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.PoincareDualityInduction

/-! The mod-two compact pairing of the constant sheaf on a geometric smooth chart. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Stacks.EtaleCohomology
open Stacks.Cohomology.GlobalSections
namespace DimensionGrowth.BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
theorem smoothBinaryCompactPairing {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] {U : Scheme.{0}}
    [IrreducibleSpace U] [TopologicalSpace.NoetherianSpace U] (d : ℕ) (f : U ⟶ Spec (.of K))
    [SmoothOfRelativeDimension d f] (j : CompactificationOf (Over.mk f)) (dim : topologicalKrullDim j.space ≤ d) :
    let L := constantModuleSheaf (ZMod 2) j.space.smallEtaleTopology
    let M := (etaleModuleExtensionByZero.{0,0} (ZMod 2) j.immersion).obj (constantModuleSheaf (ZMod 2) U.smallEtaleTopology)
    ∃ tr : Ext L M (2*d) →+ ZMod 2, Ext.IsDualityPerfect L M (2*d) tr M := by
  have unit : IsUnit (2:K) := (NeZero.ne (2:K)).isUnit
  let e := ((Marmon.geometricBinaryPointClass K) d U f j).1.some
  exact ⟨e.toAddMonoidHom, (isDualityPerfect_unitSheaf_of_isGoodTrace 2
    (Purity.localPurity (k:=K) (ℓ:=2) unit) (Marmon.geometricBinaryPoincareCore K) d f j dim e.toAddMonoidHom
    (isGoodTraceAux_of_injective unit (Marmon.geometricBinaryPointClass K) d d U f j e.toAddMonoidHom e.injective)).1⟩

/-- Compactification independence for the constant cyclic sheaf in every degree. -/
theorem cyclicCompactExt_independent {K : Type} [Field K] [IsAlgClosed K] {U : Scheme.{0}}
    (f : U ⟶ Spec (.of K)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (j c : CompactificationOf (Over.mk f)) (n : ℕ) [NeZero n] (q : ℕ) :
    let L := constantModuleSheaf (ZMod n) U.smallEtaleTopology
    Nonempty (Ext (constantModuleSheaf (ZMod n) j.space.smallEtaleTopology)
      ((etaleModuleExtensionByZero.{0,0} (ZMod n) j.immersion).obj L) q ≃+
      Ext (constantModuleSheaf (ZMod n) c.space.smallEtaleTopology)
      ((etaleModuleExtensionByZero.{0,0} (ZMod n) c.immersion).obj L) q) :=
  nonempty_ext_addEquiv_of_compactifications n f j c _ q

end DimensionGrowth.BettiPhaseGraph
