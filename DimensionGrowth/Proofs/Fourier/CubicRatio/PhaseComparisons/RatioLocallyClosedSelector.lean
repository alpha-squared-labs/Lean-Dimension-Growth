/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityCanonicalSelectorStability
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneStacksBoundaryRestriction
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityCanonicalSelectorStability

/-! On locally closed scheme loci the canonical selector is the ordinary
open extension on the closure, followed by closed direct image. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open Stacks.EtaleCohomology
open scoped ZeroObject
namespace DimensionGrowth.RatioLeray
open EndpointOrthogonality Deligne EtaleCompactSections EtaleLinearHom BettiPhaseGraph
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
variable {X Z : Scheme.{0}} (R : Type) [CommRing R] (W : Set X)
local notation "Sh" Y:arg => ModSheaf Y R
local notation "openPart" U:arg => etaleModuleOpenRestriction (Scheme.Opens.ι U) R ⋙ extensionByZero (Scheme.Opens.ι U) R
local notation "edge" O:arg => constructibleBoundaryFunctor (R:=R) O
local notation "U₀" => schemeSupportExterior W
local notation "U₁" => schemeSupportExterior (closure W \ W)
local notation "lift" Y:arg => sheafCompose (Scheme.smallEtaleTopology Y) (ModuleCat.uliftFunctor.{1,0} R)

private def discardInside (O : X.Opens) (D : Sh X ⥤ Sh X) :
    constructibleOpenFunctor O (0 : Sh X ⥤ Sh X) D ≅ D ⋙ (edge O) := by
  let L := (0 : Sh X ⥤ Sh X) ⋙ (openPart O)
  let Q := D ⋙ (edge O)
  have : (extensionByZero O.ι R).IsLeftAdjoint := (extensionByZeroAdjunction O.ι).isLeftAdjoint
  have z : IsZero L := Functor.isZero _ fun F ↦ (openPart O).map_isZero
    (((evaluation (Sh X) (Sh X)).obj F).map_isZero (isZero_zero _))
  have : IsIso (biprod.snd : L ⊞ Q ⟶ Q) := (ShortComplex.Splitting.ofHasBinaryBiproduct L Q).shortExact.isIso_g_iff.mpr z
  exact biprod.uniqueUpToIso L Q (pointwiseBinaryBicone.isBilimit L Q) ≪≫ asIso biprod.snd

private def discardOutside (O : X.Opens) :
    constructibleOpenFunctor O (𝟭 (Sh X)) (0 : Sh X ⥤ Sh X) ≅ (openPart O) := by
  let L := (𝟭 (Sh X)) ⋙ (openPart O)
  let Q := (0 : Sh X ⥤ Sh X) ⋙ (edge O)
  have z : IsZero Q := Functor.isZero _ fun F ↦ (edge O).map_isZero
    (((evaluation (Sh X) (Sh X)).obj F).map_isZero (isZero_zero _))
  have : IsIso (biprod.inl : L ⟶ L ⊞ Q) := (ShortComplex.Splitting.ofHasBinaryBiproduct L Q).shortExact.isIso_f_iff.mpr z
  exact biprod.uniqueUpToIso L Q (pointwiseBinaryBicone.isBilimit L Q) ≪≫ (asIso biprod.inl).symm ≪≫ (openPart O).leftUnitor

/-- At each positive depth the complete canonical cut on a locally closed
locus has only its open-in-closure coefficient on the original source. -/
def locallyClosedSelectorIso (loc : IsLocallyClosed W) (d : ℕ) :
    (schemeSupportCut W (d+1)).selector R ≅ (openPart (U₁)) ⋙ (edge (U₀)) := by
  have closed : IsClosed (closure W \ W) := isOpen_compl_iff.mp loc.isOpen_coborder
  have rest : W ∩ closure (closure W \ W) = ∅ := by
    rw [closed.closure_eq]
    exact Set.eq_empty_iff_forall_notMem.mpr (fun _ h ↦ h.2.2 h.1)
  let child := schemeSupportCut (W ∩ closure (closure W \ W)) d
  have z : child.support = ∅ := by
    change (schemeSupportCut _ d).support = ∅
    rw [EndpointOrthogonality.support_eq,rest,Set.empty_sdiff]
  let inner := EndpointOrthogonality.branchCongr R (U₁) (Iso.refl (𝟭 (Sh X))) (EndpointOrthogonality.zeroSelector R child z) ≪≫ discardOutside R (U₁)
  exact EndpointOrthogonality.branchCongr R (U₀) (Iso.refl 0) inner ≪≫ discardInside R (U₀) _

/-- In a closed presentation of the closure this is the actual open
localization on the closed scheme, then its proper direct image. -/
def locallyClosedSelector_closedModel (loc : IsLocallyClosed W) (d : ℕ) (z : Z ⟶ X) [IsClosedImmersion z]
    (closed : Set.range z.base = closure W) :
    (schemeSupportCut W (d+1)).selector R ⋙ (lift X) ≅
      arithmeticPullback z (ModuleCat.{0} R) ⋙ (openPart (z ⁻¹ᵁ (U₁))) ⋙ (lift Z) ⋙ Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} R z := by
  have comp : Set.range (U₀).ι.base = (Set.range z.base)ᶜ := by rw [Scheme.Opens.range_ι,closed]; rfl
  let push := Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} R z
  let e := smallBoundaryLift R (U₀) z comp ≪≫ Functor.isoWhiskerRight (liftedModuleInverseImage R z) push
  exact Functor.isoWhiskerRight (locallyClosedSelectorIso R W loc d) (lift X) ≪≫
    Functor.isoWhiskerLeft (openPart (U₁)) e ≪≫
      Functor.isoWhiskerRight (openPartBaseChange z (U₁) R) ((lift Z) ⋙ push)

end DimensionGrowth.RatioLeray
