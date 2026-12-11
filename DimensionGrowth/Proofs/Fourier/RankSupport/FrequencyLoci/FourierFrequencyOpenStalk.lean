/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierFrequencyShiftPuncture
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierInputCoverNormal

/-! Restriction to principal opens in the frequency line computes the stalk
of the original derived open direct image on the full affine frequency chart. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] (c d : R)
local notation "V" => Localization.Away d
local notation "U" => Localization.Away c
local notation "W" => Localization.Away (algebraMap R (V) c)
local notation "u" => IsLocalization.Away.map (U) (W) (algebraMap R (V)) c
local notation "v" => Spec.map (CommRingCat.ofHom (u))
local notation "b" => Spec.algebraMap R (V)
local notation "j" => Spec.algebraMap R (U)
local notation "i" => Spec.algebraMap (V) (W)

/-- Puncturing the original affine chart commutes with restricting the frequency. -/
theorem frequencyOpen_punctureSquare : IsPullback (v) (i) (j) (b) := by
  have : IsLocalization ((Submonoid.powers c).map (algebraMap R (V))) (W) := by
    rw [Submonoid.map_powers]; infer_instance
  apply IsPullback.flip
  apply isPullback_SpecMap_of_isPushout
  apply CommRingCat.isPushout_of_isLocalization _ _ _ (Submonoid.powers c)
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply,IsLocalization.Away.map,IsLocalization.map_eq]

variable (z : GeometricPoint (Spec (.of R))) (hd : IsUnit ((Spec.preimage z.hom).hom d))

/-- A geometric point for which the chosen frequency denominator is invertible
lifts to the principal open over the same separably closed field. -/
@[expose] def frequencyOpen_point : GeometricPoint (Spec (.of (V))) :=
  ⟨_, Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift (S := (V)) d hd))⟩
local notation "z₁" => frequencyOpen_point d z hd

theorem frequencyOpen_point_over : (z₁).hom ≫ (b) = z.hom := by
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  refine Eq.trans ?_ (Spec.map_preimage z.hom)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact IsLocalization.Away.lift_eq d hd a

theorem frequencyOpen_point_coordinate (hc : (Spec.preimage z.hom).hom c = 0) :
    (Spec.preimage (z₁).hom).hom (algebraMap R (V) c) = 0 := by
  change (Spec.preimage (Spec.map _)).hom _ = _
  rw [Spec.preimage_map]
  exact (IsLocalization.Away.lift_eq d hd c).trans hc

variable (Λ : Type) [CommRing Λ]
local notation "pf" f:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f
local notation "pb" f:arg => etaleModuleDerivedInverseImage.{0,0} Λ f

/-- The stalk on the unrestricted affine frequency chart is recovered from
the pulled-back input on any frequency principal open containing the point. -/
def frequencyOpen_stalkIso (K : DerivedCategory (EtaleModules.{0,0} Λ (Spec (.of (U))))) (n : ℤ) :
    (Scheme.pointSmallEtale z.hom).sheafFiber.obj ((DerivedCategory.homologyFunctor _ n).obj ((pf (j)).obj K)) ≅
      (Scheme.pointSmallEtale (z₁).hom).sheafFiber.obj ((DerivedCategory.homologyFunctor _ n).obj
        ((pf (i)).obj ((pb (v)).obj K))) := by
  let sq := frequencyOpen_punctureSquare c d
  have := isIso_etaleModuleDerivedBaseChange_of_isOpenImmersion_unconditional.{0,0} Λ (j) (b) (v) (i) sq
  have e := baseChangeDirectImageStalkIso Λ (j) (b) (i) (v) sq.w K n (z₁).hom (by infer_instance)
  rw [frequencyOpen_point_over] at e
  exact e.symm

end DimensionGrowth.Fourier
