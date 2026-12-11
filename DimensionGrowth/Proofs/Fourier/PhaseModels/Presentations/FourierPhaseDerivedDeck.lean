/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteDerivedDeck
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseDirectProjector
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseFiniteProjection

/-! For the original Artin–Schreier phase, the inverse deck operator
in its character projector is the geometric action on the finite
derived direct image of the constant sheaf in degree zero. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EtaleCompactSections ArtinSchreierTwist EtaleSiteComparison
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A] [Nontrivial A] (r : A)
    (Λ : Type) [CommRing Λ]
local notation "et" => (finiteEtale_fibre k A r).1
local notation "V" => siteObject k r (et)
local notation "X" => (V).left
local notation "Y" => Spec (.of A)
local notation "π" => (V).hom
local notation "M₀" => ModuleCat.{0} Λ
local notation "M₁" => ModuleCat.{1} Λ
local notation "L" S:arg => sheafCompose (Scheme.smallEtaleTopology S) (ModuleCat.uliftFunctor.{1,0} Λ)
local notation "C₀" => (constantSheaf (X).smallEtaleTopology (M₀)).obj (ModuleCat.of Λ Λ)
local notation "C₁" => (L (X)).obj (C₀)
local notation "F" => Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} Λ (π)
local notation "s" S:arg => DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ S) 0
variable (a : k)
local notation "d" => coverDeckSchemeIso (V) (siteDeckIso r (et) a).symm
local notation "hd" => MorphismProperty.Over.w (siteDeckIso r (et) a).inv
local notation "P" => etaleModuleInverseImage.{0,0} Λ (d).hom
local notation "ρ" => moduleRestrictionIso Λ (d).hom (d) (Iso.refl _)
local notation "v₀" => inv (isoRestrictionConstant (d) (M₀) (ModuleCat.of Λ Λ))
local notation "v₁" => (L (X)).map (v₀)

/-- Finiteness of the scheme map of the original Artin–Schreier cover. -/
theorem phaseDerivedCoverFinite : IsFinite (π) := by
  have fin : Module.Finite A (Cover k r) := Module.Finite.of_basis (finiteEtale_fibre k A r).2.some
  exact (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap A (Cover k r)))).mpr
    (RingHom.finite_algebraMap.mpr fin)

/-- Coefficient lifting takes the phase's original inverse translation
to the geometric deck map on the lifted finite direct image. -/
theorem phaseInverseDeck_lift :
    (L (Y)).map (phaseInverseDeck r Λ a) =
      (directImageDeckComparison (π) (d) (hd) (M₁)).hom.app (C₁) ≫ (F).map (v₁) := by
  unfold phaseInverseDeck schemeConstantDeck
  rw [Functor.map_comp]
  apply congrArg (· ≫ (F).map (v₁))
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  change (ModuleCat.uliftFunctor.{1,0} Λ).map (((directImageDeckComparison (π) (d) (hd) (M₀)).hom.app (C₀)).hom.app U) = _
  rw [directImageDeckComparison_app,directImageDeckComparison_app]
  rfl

/-- On the original covering space, after the canonical finite pushforward
comparison, the derived action on the unit in degree zero is the actual
inverse translation occurring in the phase projector. -/
theorem phaseInverseDeck_derivedSingle :
    letI := phaseDerivedCoverFinite (k := k) r
    let u := ((P).mapDerivedCategorySingleFunctor 0).hom.app (C₁) ≫ (s (X)).map ((ρ).hom.app (C₁) ≫ (v₁))
    let cmp := (finiteDerivedDirectImageSingleIso Λ (π) 0).app (C₁)
    finiteDerivedDeckAction Λ (π) (d) (hd) ((s (X)).obj (C₁)) u ≫ cmp.hom =
      cmp.hom ≫ (s (Y)).map ((L (Y)).map (phaseInverseDeck r Λ a)) := by
  have := phaseDerivedCoverFinite (k := k) r
  rw [phaseInverseDeck_lift]
  exact finiteDerivedDeckAction_single Λ (π) (d) (hd) (C₁) (v₁) 0

/-- After the finite tensor isomorphism, the original phase translation
is conjugation of the derived geometric action by the proper projection map. -/
theorem phaseInverseDeck_finiteProjection (tors : IsAddTorsion Λ) (K : DerivedCategory (EtaleModules.{0,0} Λ (Y))) :
    letI := phaseDerivedCoverFinite (k := k) r
    let E := (s (X)).obj (C₁)
    let u := ((P).mapDerivedCategorySingleFunctor 0).hom.app (C₁) ≫ (s (X)).map ((ρ).hom.app (C₁) ≫ (v₁))
    let tensor := (etaleDerivedTensor.{0,0} Λ (Y)).flip.obj K
    let proj := etalePushforwardProjectionMap.{0,0} Λ (π) E K
    letI : IsIso proj := isIso_etalePushforwardProjectionMap_of_isProper Λ tors (π) E K
    let e := finiteDirectImageTensorIso Λ (π) tors (C₁) K
    tensor.map ((s (Y)).map ((L (Y)).map (phaseInverseDeck r Λ a))) ≫ e.hom =
      e.hom ≫ inv proj ≫ tensor.map (finiteDerivedDeckAction Λ (π) (d) (hd) E u) ≫ proj := by
  have := phaseDerivedCoverFinite (k := k) r
  let E := (s (X)).obj (C₁)
  let u := ((P).mapDerivedCategorySingleFunctor 0).hom.app (C₁) ≫ (s (X)).map ((ρ).hom.app (C₁) ≫ (v₁))
  let op := finiteDerivedDeckAction Λ (π) (d) (hd) E u
  let orig := (s (Y)).map ((L (Y)).map (phaseInverseDeck r Λ a))
  let C := (finiteDerivedDirectImageSingleIso Λ (π) 0).app (C₁)
  let T := (etaleDerivedTensor.{0,0} Λ (Y)).flip.obj K
  let p := etalePushforwardProjectionMap.{0,0} Λ (π) E K
  have : IsIso p := isIso_etalePushforwardProjectionMap_of_isProper Λ tors (π) E K
  have h : op ≫ C.hom = C.hom ≫ orig := phaseInverseDeck_derivedSingle r Λ a
  have k : orig ≫ C.inv = C.inv ≫ op := by
    apply (cancel_mono C.hom).mp
    simp only [Category.assoc,C.inv_hom_id,h,C.inv_hom_id_assoc]
    exact Category.comp_id orig
  change T.map orig ≫ T.map C.inv ≫ p = (T.map C.inv ≫ p) ≫ inv p ≫ T.map op ≫ p
  rw [Category.assoc,IsIso.hom_inv_id_assoc,← Category.assoc,← T.map_comp,k,T.map_comp,Category.assoc]

end DimensionGrowth.Fourier
