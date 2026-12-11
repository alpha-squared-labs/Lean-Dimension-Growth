/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneStacksSelector
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleStacksExtensionByZero
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiConstructibleCoefficients
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftFiniteColimits

/-! The two pieces of a canonical cut are the actual open and closed
coefficients in the Stacks localization triangle. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open EtaleCompactSections EtaleSiteComparison
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] moduleCat_hasLimitsOfSize SmallEtale.hasWeakSheafify_over_moduleCat_ring
variable {X Z : Scheme.{0}} (R : Type) [CommRing R] (O : X.Opens)
local notation "M" => ModuleCat.{0} R
local notation "L" => ModuleCat.uliftFunctor.{1,0} R
local notation "lift" Y:arg => sheafCompose (Scheme.smallEtaleTopology Y) (L)
local notation "res" => etaleModuleOpenRestriction O.ι R
local notation "part" => (res) ⋙ extensionByZero O.ι R
local notation "eps" => (extensionByZeroAdjunction (R:=R) O.ι).counit
local notation "large" => etaleModuleOpenPart R O.ι
local notation "counit" => (etaleModuleExtensionByZeroAdj.{0,0} R O.ι).counit

def smallOpenLift : (lift X) ⋙ (large) ≅ (part) ⋙ (lift X) :=
  Functor.isoWhiskerLeft (res) (coefficientLiftStacksModuleExtensionByZero O.ι R)

theorem smallOpenLift_counit (F : Sheaf X.smallEtaleTopology (M)) :
    (smallOpenLift R O).hom.app F ≫ (lift X).map ((eps).app F) = (counit).app ((lift X).obj F) := by
  let a := extensionByZeroAdjunction (R:=R) O.ι
  let b := etaleModuleExtensionByZeroAdj.{0,0} R O.ι
  let c := (openSite O.ι).sheafComposeSheafPushforwardIso (M) O.toScheme.smallEtaleTopology X.smallEtaleTopology (L)
  have h := mateEquiv_counit_symm a b (TwoSquare.mk _ _ _ _ c.inv) F
  exact h.symm.trans (by rw [show c.inv.app F = 𝟙 _ from rfl,(etaleModuleExtensionByZero.{0,0} R O.ι).map_id,Category.id_comp])

theorem smallModuleLift_finiteColimits (Y : Scheme.{0}) : PreservesFiniteColimits (lift Y) := by
  let J := Y.smallEtaleTopology
  have := smallEtaleModuleLiftPreservesSheafification R Y
  let v := sheafComposeNatIso J (L) (sheafificationAdjunction J (M)) (sheafificationAdjunction J (ModuleCat.{1} R))
  have upFinite : PreservesFiniteColimits ((Functor.whiskeringRight Y.Etaleᵒᵖ (M) (ModuleCat.{1} R)).obj (L)) := by
    constructor
    intro I _ _
    have : PreservesColimitsOfShape I (L) := ModuleCat.uliftFunctor_preservesColimitsOfShape.{1,0,0,0,0} R I
    infer_instance
  have : PreservesFiniteColimits (presheafToSheaf J (M) ⋙ (lift Y)) := preservesFiniteColimits_of_natIso v
  exact Stacks.SheafOfModules.preservesFiniteColimits_of_reflector (sheafificationAdjunction J (M)) (lift Y)

variable (z : Z ⟶ X) [IsClosedImmersion z] (comp : Set.range O.ι.base = (Set.range z.base)ᶜ)
local notation "eta" => (etaleModuleInverseImageAdj.{0,0} R z).unit
local notation "edge" => constructibleBoundaryFunctor (R:=R) O
local notation "closed" => etaleModuleClosedPart R z

include comp in
def smallBoundaryLiftApp (F : Sheaf X.smallEtaleTopology (M)) :
    (lift X).obj ((edge).obj F) ≅ (closed).obj ((lift X).obj F) := by
  have := smallModuleLift_finiteColimits R X
  let i := PreservesCokernel.iso (lift X) ((eps).app F)
  let a := cokernel.mapIso ((lift X).map ((eps).app F)) ((counit).app ((lift X).obj F)) ((smallOpenLift R O).symm.app F) (Iso.refl _)
    (by rw [Iso.refl_hom,Category.comp_id,← smallOpenLift_counit R O F]; simp)
  let h := (shortExact_etaleModuleExtensionByZero_directImage R z O.ι comp ((lift X).obj F)).choose_spec
  exact i ≪≫ a ≪≫ (cokernelIsCokernel _).coconePointUniqueUpToIso h.gIsCokernel

include comp in
@[reassoc] theorem smallBoundaryLiftApp_projection (F : Sheaf X.smallEtaleTopology (M)) :
    (lift X).map (cokernel.π ((eps).app F)) ≫ (smallBoundaryLiftApp R O z comp F).hom = (eta).app ((lift X).obj F) := by
  have := smallModuleLift_finiteColimits R X
  let u := (eps).app F
  let h := (shortExact_etaleModuleExtensionByZero_directImage R z O.ι comp ((lift X).obj F)).choose_spec
  have first : (lift X).map (cokernel.π u) ≫ (PreservesCokernel.iso (lift X) u).hom = cokernel.π ((lift X).map u) := by
    apply (cancel_mono (PreservesCokernel.iso (lift X) u).inv).mp
    rw [Category.assoc,Iso.hom_inv_id,Category.comp_id,PreservesCokernel.iso_inv,π_comp_cokernelComparison]
  dsimp only [smallBoundaryLiftApp,Iso.trans_hom,cokernel.mapIso_hom]
  rw [← Category.assoc,first]
  simp only [u,cokernel.mapIso_hom,cokernel.map,cokernel.π_desc_assoc,Iso.refl_hom,Category.id_comp]
  exact (cokernelIsCokernel _).comp_coconePointUniqueUpToIso_hom h.gIsCokernel WalkingParallelPair.one

/-- The original boundary quotient, lifted coefficientwise, is closed
restriction and direct image. The comparison is natural in each sheaf. -/
def smallBoundaryLift : (edge) ⋙ (lift X) ≅ (lift X) ⋙ (closed) := by
  have := smallModuleLift_finiteColimits R X
  refine NatIso.ofComponents (smallBoundaryLiftApp R O z comp) ?_
  intro F G a
  apply (cancel_epi ((lift X).map (cokernel.π ((eps).app F)))).mp
  change (lift X).map _ ≫ (lift X).map ((edge).map a) ≫ _ = _
  rw [← Category.assoc,← Functor.map_comp]
  dsimp only [constructibleBoundaryFunctor]
  rw [cokernel.π_desc,Functor.map_comp,Category.assoc,smallBoundaryLiftApp_projection,
    ← Category.assoc _ (smallBoundaryLiftApp R O z comp F).hom _,smallBoundaryLiftApp_projection]
  exact (eta).naturality ((lift X).map a)

end DimensionGrowth.Deligne
