/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationLevelPairingPerfect
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseCoefficientExactness
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.DeligneConjectureConclusions
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationLevels
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleRestrictScalarsCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionDualCoefficients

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

variable (B : BigEtaleSite.{0}) (S : B.Scheme) [ConnectedSpace S.obj] (x : GeometricPoint S.obj)
    {r : ℕ} (ρ : EtaleFundamentalGroup S.obj x →* GL (Fin r) ℤ_[2]) (cont : Continuous ρ)
    [IsNoetherian S.obj]
    [∀ (n : ℕ) (U V : B.Scheme) (g : V ⟶ U),
      ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous (ModuleCat.{1} (ZMod (2^(n+1))))
        (SmallEtale.topology B U.obj U.property) (SmallEtale.topology B V.obj V.property)).IsRightAdjoint]
local instance compactRestrictionWeakSheafify (Y : Scheme.{0}) (N : ℕ) (V : Y.Etale) :
    HasWeakSheafify (Y.smallEtaleTopology.over V) (ModuleCat.{1} (ZMod N)) :=
  haveI := Stacks.ConstantSheaf.hasSheafify_moduleCat.{1,0,0,1} (Y.smallEtaleTopology.over V) (ZMod N)
  inferInstance

theorem representationLevel_dualCoefficients (n : ℕ) :
    let F := (lisseEtaleSheaf B S x (ZMod (2^(n+1)))).obj (levelModule.{1,1} ρ cont (n+1))
    let G := (lisseEtaleSheaf B S x (ZMod (2^(n+1)))).obj
      (levelModule.{1,1} (contragredient ρ) (continuous_contragredient cont) (n+1))
    Nonempty (ExactPairing F G) := by
  intro F G
  have lisse : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod (2^(n+1))) S.obj.smallEtaleTopology G :=
    isFiniteTypeLocallyConstant_etaleLevel_representationLAdicSheaf B S x _ _ n
  let μ := levelTensorHom B S x ρ cont (n+1)
  have : ∀ V : S.obj.Etale, (S.obj.smallEtaleTopology.over V).WEqualsLocallyBijective
      (ModuleCat.{1} (ZMod (2^(n+1)))) :=
    fun V ↦ Stacks.ConstantSheaf.wEqualsLocallyBijective_moduleCat.{0,1,1,0} _ _
  let : ExactPairing G F := by
    refine Stacks.SheafDuality.exactPairingOfPerfect (isConservativeFamilyOfPoints_geometricPointsAt B S)
      μ lisse ?_ ?_
    · rintro ⟨_,⟨y⟩⟩
      exact flat_sheafFiber_ulift_of_flat _ _ _ (flat_sheafFiber_of_powExact _
        (powExact_etaleLevel_representationLAdicSheaf B S x (contragredient ρ) (continuous_contragredient cont) n)
        (geometricPointAt S.obj y).hom)
    · rintro ⟨_,⟨y⟩⟩
      convert Function.Bijective.comp (LinearEquiv.congrRight (Stacks.SheafDuality.unitEquiv
        ((Scheme.pointSmallEtale (geometricPointAt S.obj y).hom).ulift.{1}).sheafFiber)).bijective
          (bijective_levelTensorHom_ulift B S x ρ cont (n+1) (geometricPointAt S.obj y)) using 1
      funext b
      ext g
      rfl
  exact ⟨BraidedCategory.exactPairing_swap G F⟩

end DimensionGrowth.BettiPhaseGraph
