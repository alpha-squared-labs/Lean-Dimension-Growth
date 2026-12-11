/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FunctionFields.FourierFunctionFieldStrictFibre
public import Mathlib.RingTheory.Localization.Away.Basic

/-! Inverting a parameter centred in the maximal ideal of a local ring agrees
with base change from the affine line to its rational function field. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial IsLocalRing
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k A : Type} [Field k] [CommRing A] [IsLocalRing A] (θ : k[X] →+* A)
    (center : θ X ∈ maximalIdeal A)
local notation "D" => Localization.Away (θ X)
local notation "L" => RatFunc k
local notation "den" => nonZeroDivisors k[X]
local notation "ℓ" => algebraMap A D

include center in
/-- After inverting the local parameter, every nonzero polynomial in it becomes a unit. -/
theorem fourierPuncture_polynomialUnit (p : k[X]) (nz : p ≠ 0) : IsUnit (ℓ (θ p)) := by
  obtain ⟨q,fac,hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p nz 0
  rw [map_zero,sub_zero,X_dvd_iff] at hq
  have unit : IsUnit (θ q) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    have e : ((residue A).comp θ) q = ((residue A).comp θ) (C (q.coeff 0)) := by
      let h := (residue A).comp θ
      calc
        h q = h (q.eval₂ C X) := by rw [eval₂_C_X]
        _ = q.eval₂ (h.comp C) (h X) := hom_eval₂ q C h X
        _ = h (C (q.coeff 0)) := by
          rw [show h X = 0 from (residue_eq_zero_iff _).mpr center, eval₂_at_zero]
          rfl
    rw [← RingHom.comp_apply,e]
    exact (((isUnit_iff_ne_zero.mpr hq).map C).map ((residue A).comp θ)).ne_zero
  rw [fac,map_zero,sub_zero,map_mul,map_pow,map_mul,map_pow]
  exact ((IsLocalization.Away.algebraMap_isUnit (θ X)).pow _).mul (unit.map _)

include center in
theorem fourierPuncture_isLocalization : IsLocalization ((den).map θ) D := by
  apply IsLocalization.of_le (Submonoid.powers (θ X)) ((den).map θ)
  · exact Submonoid.powers_le.mpr ⟨X,mem_nonZeroDivisors_iff_ne_zero.mpr X_ne_zero,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact fourierPuncture_polynomialUnit θ center p (nonZeroDivisors.ne_zero hp)

def fourierPuncture_genericMap : L →+* D := IsLocalization.lift (M := den) (S := L)
  (g := (ℓ).comp θ) (fun p ↦ fourierPuncture_polynomialUnit θ center p (nonZeroDivisors.ne_zero p.property))

theorem fourierPuncture_genericMap_comp : (fourierPuncture_genericMap θ center).comp (algebraMap k[X] L) = (ℓ).comp θ :=
  RingHom.ext fun _ ↦ IsLocalization.lift_eq ..

/-- The strict local ring with the parameter inverted is the actual base change to k(t). -/
theorem fourierPuncture_genericSquare : IsPullback (Spec.algebraMap A D) (Spec.map (CommRingCat.ofHom (fourierPuncture_genericMap θ center)))
    (Spec.map (CommRingCat.ofHom θ)) (Spec.algebraMap k[X] L) := by
  have := fourierPuncture_isLocalization θ center
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization θ
    (fourierPuncture_genericMap θ center) (fourierPuncture_genericMap_comp θ center) (den))

def fourierPuncture_openMap : Localization.Away (X : k[X]) →+* D :=
  IsLocalization.Away.map (Localization.Away (X : k[X])) D θ X

omit [IsLocalRing A] in
/-- The same local scheme is the base change to the punctured coordinate line. -/
theorem fourierPuncture_openSquare : IsPullback (Spec.algebraMap A D) (Spec.map (CommRingCat.ofHom (fourierPuncture_openMap θ)))
    (Spec.map (CommRingCat.ofHom θ)) (Spec.algebraMap k[X] (Localization.Away (X : k[X]))) := by
  have : IsLocalization ((Submonoid.powers (X : k[X])).map θ) D := by
    rw [Submonoid.map_powers]
    infer_instance
  apply isPullback_SpecMap_of_isPushout
  apply CommRingCat.isPushout_of_isLocalization θ _ _ (Submonoid.powers (X : k[X]))
  apply RingHom.ext
  intro x
  unfold fourierPuncture_openMap IsLocalization.Away.map
  simp only [RingHom.comp_apply, IsLocalization.map_eq]
end DimensionGrowth
