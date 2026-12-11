/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionRepresentation
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionCyclicTransfer
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationDualFibres
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.TopCohomologyCount
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineFourierKernel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocallyConstantPullback.InverseImageFiniteTypeLocallyConstant

/-! Complementary compact restriction on the actual sheaf of an integral
representation, pulled back to the geometric ambient chart and its section. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Abelian
open CategoryTheory.Limits CategoryTheory.MonoidalCategory Stacks.EtaleCohomology Matrix
namespace DimensionGrowth.BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard compactDualHasExt compactDualHasSheafify
  cyclicCompactRestrictionSliceSheafify Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (B : BigEtaleSite.{0}) (S : B.Scheme) [ConnectedSpace S.obj] (x : GeometricPoint S.obj)
    {r : ℕ} (ρ : EtaleFundamentalGroup S.obj x →* GL (Fin r) ℤ_[2]) (cont : Continuous ρ)
    [IsNoetherian S.obj]
    [∀ (n : ℕ) (U V : B.Scheme) (g : V ⟶ U),
      ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous (ModuleCat.{1} (ZMod (2^(n+1))))
        (SmallEtale.topology B U.obj U.property) (SmallEtale.topology B V.obj V.property)).IsRightAdjoint]
    {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] {X Y : Scheme.{0}}
    [IrreducibleSpace X] [IrreducibleSpace Y] [IsAffine X] [IsAffine Y]
    (a : X ⟶ S.obj) (i : Y ⟶ X) (d : ℕ) (f : X ⟶ Spec (.of K))
    [SmoothOfRelativeDimension (d+1) f] [SmoothOfRelativeDimension d (i ≫ f)]
    (jX : CompactificationOf (Over.mk f)) (jY : CompactificationOf (Over.mk (i ≫ f))) (n : ℕ)
local notation "Λ" => ZMod (2^(n+1))
local notation "rep" R:arg H:arg => (lisseEtaleSheaf B S x (Λ)).obj (levelModule.{1,1} R H (n+1))
local notation "F" => (etaleModuleInverseImage.{0,0} (Λ) a).obj (rep ρ cont)
local notation "G" => (etaleModuleInverseImage.{0,0} (Λ) a).obj
    (rep (contragredient ρ) (continuous_contragredient cont))
local notation "pull" => etaleModuleInverseImage.{0,0} (Λ) i
local notation "single" M:arg => (DerivedCategory.Plus.singleFunctor _ (0:ℤ)).obj M

theorem geometricLatticeCompactSurjection (q : ℕ) (low : q ≤ d)
    (weak : Function.Injective (etaleCohomologyRestrictionMap.{0,0,1} i ((etaleModuleUnderlyingAbelian X (Λ)).obj (G)) q)) :
    ∃ t : ((compactlySupportedCohomologyGroup.{0,0} K (i ≫ f) jY (Λ) ((2*d-q : ℕ):ℤ)).obj (single ((pull).obj (F)))) →+
        ((compactlySupportedCohomologyGroup.{0,0} K f jX (Λ) ((2*(d+1)-q : ℕ):ℤ)).obj (single (F))),
      Function.Surjective t := by
  let P := rep ρ cont
  let Q := rep (contragredient ρ) (continuous_contragredient cont)
  let : ExactPairing P Q := (representationLevel_dualCoefficients B S x ρ cont n).some
  let : ExactPairing (F) (G) := ExactPairing.map (etaleModuleInverseImage.{0,0} (Λ) a) P Q
  have hp : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (Λ) S.obj.smallEtaleTopology P :=
    isFiniteTypeLocallyConstant_etaleLevel_representationLAdicSheaf B S x ρ cont n
  have hX : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (Λ) X.smallEtaleTopology (F) :=
    Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_sheafPullback S.obj.smallEtaleTopology X.smallEtaleTopology (Λ)
      (Stacks.EtaleCohomology.smallEtaleBaseChange a) (CoverPreserving.of_isContinuous _ _ _) P hp
  obtain ⟨r,hr⟩ := cyclicCompactSurjection_of_dualRestriction (n+1) i d f jX jY (F) (G) hX q low weak
  let eX := (compactlySupportedCohomologyGroupSingleIsoExt (Λ) K f jX (F) (2*(d+1)-q)).addCommGroupIsoToAddEquiv
  let eY := (compactlySupportedCohomologyGroupSingleIsoExt (Λ) K (i ≫ f) jY ((pull).obj (F)) (2*d-q)).addCommGroupIsoToAddEquiv
  exact ⟨eX.symm.toAddMonoidHom.comp (r.comp eY.toAddMonoidHom),eX.symm.surjective.comp (hr.comp eY.surjective)⟩

end DimensionGrowth.BettiPhaseGraph
