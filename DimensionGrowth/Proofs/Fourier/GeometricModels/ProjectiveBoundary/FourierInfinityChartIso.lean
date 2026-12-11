/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityFrequencyRing
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityTranslations

/-! The finite compactification and the purely inseparable cover of the
smooth chart are the same affine scheme over the reciprocal coordinate. -/

public noncomputable section
open Polynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [CommRing A] [IsDomain A] (p e : ℕ) [Fact p.Prime] [CharP A p] (hq : 2 ≤ p^e) (ξ : A)
local notation "q" => p^e
local notation "R" => InfinityFrequencyRing A
local notation "S" => InfinitySmoothRing (q) ξ
local notation "T" => InfinityVariableFiniteRing (q) ξ
local notation "C₁" => InfinityCoverRing (q) ξ
include hq

private theorem variableCharP : CharP (T) p := by
  have : IsDomain (R) := Localization.Away.isDomain (show (X:A[X]) ≠ 0 from X_ne_zero)
  have : CharP (R) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap A (R)) (CharP.cast_eq_zero A p))
  exact infinityFiniteCharP p e hq (algebraMap A (R) ξ) (infinityOrdinaryFrequency A)

private theorem chartCharP : CharP (C₁) p := by
  have hn : 0 < (q)-1 := by omega
  have : IsDomain (S) := Localization.Away.isDomain (mul_ne_zero X_ne_zero (monic_X_pow_sub_C _ hn.ne').ne_zero)
  have : CharP (S) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap A (S)) (CharP.cast_eq_zero A p))
  have pos : 0 < q := by omega
  have := AdjoinRoot.faithfulSMul_of_monic_of_degree_pos (monic_X_pow_sub_C (infinityRootParameter (q) ξ) pos.ne') (by
    rw [degree_X_pow_sub_C pos]; exact_mod_cast pos)
  exact charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective (S) (C₁)) p

variable {B D : Type} [CommRing B] [Algebra A B] [CharP B p] [CommRing D] [Algebra A D] [CharP D p]

private def testEquiv : ((C₁) →ₐ[A] B) ≃ ((T) →ₐ[A] B) :=
  (infinityCoverPoints ξ p e hq).trans (infinityVariablePoints (q) ξ).symm

omit [IsDomain A] [CharP A p] in
private theorem testEquiv_point (f : (C₁) →ₐ[A] B) :
    infinityVariablePoints (q) ξ (testEquiv p e hq ξ f) = infinityCoverPoints ξ p e hq f :=
  Equiv.apply_symm_apply ..

omit [IsDomain A] [CharP A p] in
private theorem testEquiv_natural (g : B →ₐ[A] D) (f : (C₁) →ₐ[A] B) :
    testEquiv p e hq ξ (g.comp f) = g.comp (testEquiv p e hq ξ f) := by
  apply (infinityVariablePoints (q) ξ).injective
  rw [testEquiv_point]
  have a := infinityCoverPoints_natural ξ p e hq g f
  have b := infinityVariablePoints_natural (q) ξ g (testEquiv p e hq ξ f)
  rw [testEquiv_point] at b
  exact InfinityCoverPoint.ext (a.1.trans b.1.symm) (a.2.trans b.2.symm)

/-- Over the reciprocal base, the finite free chart with ordinary frequency
and the smooth–radicial chart with rescaled frequency are isomorphic. -/
def infinityVariableChartIso : (T) ≃ₐ[A] (C₁) := by
  letI := chartCharP p e hq ξ
  letI := variableCharP p e hq ξ
  let f := testEquiv p e hq ξ (AlgHom.id A (C₁))
  let g := (testEquiv p e hq ξ).symm (AlgHom.id A (T))
  have eqg : testEquiv p e hq ξ g = AlgHom.id A (T) := Equiv.apply_symm_apply ..
  apply AlgEquiv.ofAlgHom f g
  · apply (testEquiv p e hq ξ).injective
    rw [testEquiv_natural, eqg,AlgHom.comp_id]
  · have h := testEquiv_natural p e hq ξ g (AlgHom.id A (C₁))
    rw [AlgHom.comp_id,eqg] at h
    exact h.symm

end DimensionGrowth.Fourier
