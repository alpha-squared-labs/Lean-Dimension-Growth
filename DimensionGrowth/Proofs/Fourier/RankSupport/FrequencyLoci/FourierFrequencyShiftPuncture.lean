/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierFrequencyShift
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityDirectImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.DerivedAdjunctionUnbounded

/-! Translation of the reciprocal chart and of its geometric boundary stalks,
for the reduction in Katz–Laumon, Theorem 2.4.1, p. 157. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial
variable {A : Type} [CommRing A] (ξ : A)
local notation "R" => InfinityFrequencyRing A
local notation "S" => Localization.Away (Polynomial.X + 1 : A[X])
local notation "W" => Localization.Away (algebraMap A (R) ξ)
local notation "V" => Localization.Away (algebraMap A (S) ξ)
local notation "σ" => frequencyShiftChart A

/-- Frequency translation fixes the entire reciprocal-coordinate base. -/
theorem frequencyShiftChart_base (a : A) : (σ) (algebraMap A (R) a) = algebraMap A (S) a := by
  rw [IsScalarTower.algebraMap_apply A A[X] (R), frequencyShiftChart_polynomial,
    IsScalarTower.algebraMap_apply A A[X] (S)]
  exact congrArg (algebraMap A[X] (S)) ((Polynomial.algEquivAevalXAddC (1 : A)).commutes a)

private theorem puncturePowers :
    (Submonoid.powers (algebraMap A (R) ξ)).map (σ).toMonoidHom = Submonoid.powers (algebraMap A (S) ξ) := by
  rw [Submonoid.map_powers]
  exact congrArg Submonoid.powers (frequencyShiftChart_base ξ)

/-- Translation on the locus where the reciprocal coordinate is a unit. -/
def frequencyShiftPuncture : (W) ≃+* (V) :=
  IsLocalization.ringEquivOfRingEquiv _ _ (σ) (puncturePowers ξ)

/-- Restriction to the puncture commutes with translation. -/
theorem frequencyShiftPuncture_base (a : (R)) :
    frequencyShiftPuncture ξ (algebraMap (R) (W) a) = algebraMap (S) (V) ((σ) a) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ a

/-- The affine chart isomorphism in the direction of the frequency translation. -/
@[expose] def frequencyShiftSchemeIso : Spec (.of (S)) ≅ Spec (.of (R)) :=
  Scheme.Spec.mapIso (σ).toCommRingCatIso.op

local notation "b" => (frequencyShiftSchemeIso (A := A)).hom
local notation "v" => Spec.map (CommRingCat.ofHom (frequencyShiftPuncture ξ).toRingHom)
local notation "j" => Spec.algebraMap (R) (W)
local notation "i" => Spec.algebraMap (S) (V)

/-- The puncture after the frequency shift is the Cartesian pullback of the old puncture. -/
theorem frequencyShiftPuncture_square : IsPullback (v) (i) (j) (b) := by
  let : IsIso (v) := inferInstanceAs (IsIso (Scheme.Spec.mapIso (frequencyShiftPuncture ξ).toCommRingCatIso.op).hom)
  apply IsPullback.of_horiz_isIso
  constructor
  change (v) ≫ (j) = (i) ≫ Spec.map (CommRingCat.ofHom (σ).toRingHom)
  simp only [← Spec.map_comp]
  apply congrArg Spec.map
  ext a
  exact frequencyShiftPuncture_base ξ a

variable {Ω : Type} [Field Ω] (t : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (Localization.Away (Polynomial.X + 1 : Polynomial A))))

private theorem evalComposite {B C F : Type} [CommRing B] [CommRing C] [Field F]
    (f : B →+* C) (t : Spec (.of F) ⟶ Spec (.of C)) (a : B) :
    (Spec.preimage (t ≫ Spec.map (CommRingCat.ofHom f))).hom a = (Spec.preimage t).hom (f a) := by
  rw [Spec.preimage_comp, Spec.preimage_map]
  rfl

/-- A translated geometric boundary point still lies over the same value of the reciprocal coordinate. -/
theorem frequencyShift_boundary_value :
    (Spec.preimage (t ≫ (b))).hom (algebraMap A (R) ξ) =
      (Spec.preimage t).hom (algebraMap A (S) ξ) :=
  (evalComposite (σ).toRingHom t (algebraMap A (R) ξ)).trans
    (congrArg (Spec.preimage t).hom (frequencyShiftChart_base ξ))

variable [IsSepClosed Ω] (Λ : Type) [CommRing Λ]
    (K : DerivedCategory (EtaleModules.{0,0} Λ (Spec (CommRingCat.of (Localization.Away (algebraMap A (InfinityFrequencyRing A) ξ)))))) (n : ℤ)
local notation "pf" f:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f
local notation "pb" f:arg => etaleModuleDerivedInverseImageGeneral.{0,0} Λ f
local notation "H" Y:arg => DerivedCategory.homologyFunctor (EtaleModules.{0,0} Λ (Spec (CommRingCat.of Y))) n

/-- The translated ordinary derived open-image stalk is the original stalk
at the translated point, for any complex and every cohomological degree. -/
def frequencyShiftPuncture_stalkIso :
    (Scheme.pointSmallEtale t).sheafFiber.obj ((H (S)).obj ((pf (i)).obj ((pb (v)).obj K))) ≅
    (Scheme.pointSmallEtale (t ≫ (b))).sheafFiber.obj ((H (R)).obj ((pf (j)).obj K)) := by
  let sq := frequencyShiftPuncture_square ξ
  letI := isIso_etaleModuleDerivedBaseChange_of_isOpenImmersion_unconditional.{0,0} Λ (j) (b) (v) (i) sq
  exact baseChangeDirectImageStalkIso Λ (j) (b) (i) (v) sq.w K n t (by infer_instance)

end DimensionGrowth.Fourier
