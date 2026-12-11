/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionLevels
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.TopCohomologyCountAlgClosed
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.DenseOpenDimension
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth

/-! The compact dual at every dyadic precision, for arbitrary chosen
compactifications of a smooth irreducible affine chart. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard cyclicCompactRestrictionSliceSheafify
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] {U : Scheme.{0}} [IsAffine U]
    [IrreducibleSpace U] (d : ℕ) (f : U ⟶ Spec (.of K)) [SmoothOfRelativeDimension d f]
    (j : CompactificationOf (Over.mk f)) (m : ℕ) [NeZero m]
local notation "N" => 2^m
local notation "Λ" => ZMod (N)
local notation "J" c:arg => etaleModuleExtensionByZero.{0,0} (Λ) (CompactificationOf.immersion c)
local notation "line" S:arg => unitSheaf (X:=S) (N)

theorem smoothAffineCyclicCompactDual (F : EtaleModules.{0,0} (Λ) U)
    (lisse : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (Λ) U.smallEtaleTopology F) (q : ℕ) (le : q ≤ 2*d) :
    Nonempty (Ext (line j.space) ((J j).obj F) (2*d-q) ≃+ (Ext F (line U) q →+ Λ)) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth d f
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian U := {}
  have : TopologicalSpace.NoetherianSpace (Over.mk f).left := inferInstanceAs (TopologicalSpace.NoetherianSpace U)
  have : Nonempty U := IrreducibleSpace.toNonempty
  let i := j.immersion
  let p := j.toBase
  have : QuasiCompact i := quasiCompact_of_noetherianSpace_source i
  let t : Over.mk f ⟶ Over.mk (i.imageι ≫ p) := Over.homMk i.toImage (by
    change i.toImage ≫ i.imageι ≫ p = f
    rw [← Category.assoc,Scheme.Hom.toImage_imageι]
    exact j.obj.hom.w)
  let c : CompactificationOf (Over.mk f) := ⟨StructuredArrow.mk t,inferInstanceAs (IsOpenImmersion i.toImage),
    inferInstanceAs (IsProper (i.imageι ≫ p))⟩
  have : IsOpenImmersion c.immersion := c.property.1
  have dim : topologicalKrullDim c.space ≤ d := (topologicalKrullDim_le_of_isOpenImmersion_of_denseRange K
    (i.imageι ≫ p) i.toImage i.toImage.denseRange).trans (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field d f).le
  have unit : IsUnit (((2^m : ℕ):K)) := by simpa using (NeZero.ne (2:K)).isUnit.pow m
  obtain ⟨tr⟩ := nonempty_ext_top_addEquiv_zmod_of_isAlgClosed (N) unit d U f c
  have perfect := smoothLisseCyclicCompactPairing d f c dim m tr.toAddMonoidHom tr.injective F lisse
  obtain ⟨ch⟩ := nonempty_ext_addEquiv_of_compactifications (N) f j c F (2*d-q)
  let b := AddEquiv.ofBijective _ (perfect (2*d-q) q (by omega))
  let o := AddEquiv.ofBijective ((J c).mapExtAddHom F (line U) q)
    (Stacks.ExtAdjunction.mapExtAddHom_bijective (etaleModuleExtensionByZeroAdj.{0,0} (Λ) c.immersion) F (line U) q)
  exact ⟨(ch.trans b).trans o.symm.addMonoidHomCongrLeft⟩

end DimensionGrowth.BettiPhaseGraph
