/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiSmoothBinaryPairing
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveRestriction
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonOpenBinaryPairing
import all DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveRestriction
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricAffineVanishing
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtComparison
import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtBinaryTop
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.DenseOpenDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.ZModLocallyConstant

/-! Low compact cohomology with constant finite binary coefficients on smooth
affine charts, including finite étale covers used to trivialize characters. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Stacks.EtaleCohomology
open Stacks.Cohomology.GlobalSections
namespace DimensionGrowth.BettiPhaseGraph
open Marmon
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] {U : Scheme.{0}} [IsAffine U]
  [IrreducibleSpace U] [TopologicalSpace.NoetherianSpace U] (d : ℕ) (f : U ⟶ Spec (.of K))
  [SmoothOfRelativeDimension d f] (j : CompactificationOf (Over.mk f))
local notation "Λ" => ZMod 2
local notation "line" X:arg => constantModuleSheaf (Λ) (Scheme.smallEtaleTopology X)
local notation "J" => etaleModuleExtensionByZero.{0,0} (Λ) j.immersion
local notation "C" => (J).obj (line U)

theorem smoothAffineBinaryCompactExt (dim : topologicalKrullDim j.space ≤ d) (q : ℕ) (low : q < d) :
    Subsingleton (Ext (line j.space) (C) q) := by
  obtain ⟨tr,dual⟩ := smoothBinaryCompactPairing d f j dim
  let G := (constantSheaf U.smallEtaleTopology AddCommGrpCat.{1}).obj (AddCommGrpCat.of (ULift.{1} (ZMod 2)))
  have eq : topologicalKrullDim U ≤ d := j.immersion.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans dim
  have : Smooth f := SmoothOfRelativeDimension.smooth d f
  have vanish : Subsingleton (Sheaf.H.{1} G (2*d-q)) :=
    fourierGeometricAffineVanishing d K f eq 1 G (by simpa using nsmul_id_constantSheaf_zmod.{1} 2 U.smallEtaleTopology)
      (2*d-q) (by omega)
  have : Subsingleton (Ext (C) (C) (2*d-q)) := @Function.Injective.subsingleton _ _ _ (complementOrdinaryBinaryExt j.immersion (2*d-q)).injective vanish
  exact (dual q (2*d-q) (by omega)).injective.subsingleton

theorem smoothAffineCyclicCompactExt (dim : topologicalKrullDim j.space ≤ d) (q : ℕ) (low : q < d) (a : ℕ) :
    Subsingleton (Ext (constantModuleSheaf (ZMod (2^(a+1))) j.space.smallEtaleTopology)
      ((etaleModuleExtensionByZero.{0,0} (ZMod (2^(a+1))) j.immersion).obj
        (constantModuleSheaf (ZMod (2^(a+1))) U.smallEtaleTopology)) q) := by
  have z := smoothAffineBinaryCompactExt d f j dim q low
  have binary := @Function.Injective.subsingleton _ _ _ (complementCompactBinaryExt j.immersion q).symm.injective z
  have h := complementCompactVanishing_of_binary j.immersion q binary a
  exact @Function.Injective.subsingleton _ _ _ (complementCompactCyclicExt j.immersion _ q).injective h

/-- On an arbitrary compactification, compute on the closure of the open.
Extraneous components at infinity do not change compactly supported cohomology. -/
theorem smoothAffineCyclicCompact (dim : topologicalKrullDim U ≤ d) (q : ℕ) (low : q < d) (a : ℕ) :
    Subsingleton (EtaleCompactSections.compactCohomology j.immersion
      ((constantSheaf U.smallEtaleTopology (ModuleCat.{0} (ZMod (2^(a+1))))).obj (ModuleCat.of _ (ZMod (2^(a+1))))) q) := by
  let R := ZMod (2^(a+1))
  let i := j.immersion
  let p := j.toBase
  have : Smooth f := SmoothOfRelativeDimension.smooth d f
  have : TopologicalSpace.NoetherianSpace (Over.mk f).left := inferInstanceAs (TopologicalSpace.NoetherianSpace U)
  have : QuasiCompact i := quasiCompact_of_noetherianSpace_source i
  let t : Over.mk f ⟶ Over.mk (i.imageι ≫ p) := Over.homMk i.toImage (by
    change i.toImage ≫ i.imageι ≫ p = f
    rw [← Category.assoc,Scheme.Hom.toImage_imageι]
    exact j.obj.hom.w)
  let c : CompactificationOf (Over.mk f) := ⟨StructuredArrow.mk t,inferInstanceAs (IsOpenImmersion i.toImage),
    inferInstanceAs (IsProper (i.imageι ≫ p))⟩
  have small := (topologicalKrullDim_le_of_isOpenImmersion_of_denseRange K (i.imageι ≫ p) i.toImage i.toImage.denseRange).trans dim
  have z := smoothAffineCyclicCompactExt d f c small q low a
  let e := fourierStacksExtSchematicClosure i R q
  let h := ((fourierStacksConstantCompactEquiv i R q).trans (fourierStacksConstantCompactExtEquiv i R q)).trans e
  exact @Function.Injective.subsingleton _ _ _ h.injective z

end DimensionGrowth.BettiPhaseGraph
