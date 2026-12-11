/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityFactorization

/-! The affine factorization at infinity represents the reciprocal equation
of Katz–Laumon on all test algebras, including nonreduced ones. -/

public noncomputable section
open Polynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [CommRing A] (n : ℕ) (ξ : A) {B : Type} [CommRing B] [Algebra A B]
local notation "S₀" => InfinitySmoothRing n ξ
local notation "T₀" => InfinityCoverRing n ξ
local notation "a₀" => infinityRootParameter n ξ
local notation "z₀" => infinityFrequencyUnit n ξ
local notation "d₀" => infinityOpenPolynomial n ξ
local notation "P₀" => ((X : Polynomial (S₀))^n - C (a₀))
local notation "s₀" => IsScalarTower.toAlgHom A (S₀) (T₀)
local notation "ξB" => algebraMap A B ξ

private theorem chartOpenUnit_iff (t : B) (z : Bˣ) (eqn : (ξB) = t^n * z) :
    IsUnit ((z : B) * ((z : B)^(n-1) - (ξB)^(n-1))) ↔ IsUnit (1-(t^n)^(n-1)) := by
  have w : (z : B)^(n-1) - (ξB)^(n-1) = (z : B)^(n-1) * (1-(t^n)^(n-1)) := by
    rw [eqn, mul_pow]; ring
  rw [w, IsUnit.mul_iff, IsUnit.mul_iff]
  simp [z.isUnit,(z.isUnit.pow (n-1))]

private def chartSmoothLift (v : InfinityRootPoint B n (ξB)) : (S₀) →ₐ[A] B :=
  IsLocalization.Away.liftAlgHom (S := (S₀)) (d₀) (f := aeval (v.z : B)) (by
    simpa [infinityOpenPolynomial] using (chartOpenUnit_iff n ξ v.t v.z v.equation).2 v.openUnit)

private theorem chartSmoothLift_frequency (v : InfinityRootPoint B n (ξB)) :
    Units.map (chartSmoothLift n ξ v).toRingHom.toMonoidHom (z₀) = v.z := by
  apply Units.ext
  change chartSmoothLift n ξ v (↑(z₀)) = (v.z : B)
  simp [chartSmoothLift,infinityFrequencyUnit,IsLocalization.Away.lift_eq]

private theorem chart_parameter (g : (S₀) →ₐ[A] B) :
    g (a₀) = (ξB) * ↑((Units.map g.toRingHom.toMonoidHom (z₀))⁻¹) := by
  simp [infinityRootParameter]

private def chartCoverLift (v : InfinityRootPoint B n (ξB)) : (T₀) →ₐ[A] B :=
  AdjoinRoot.liftAlgHom (P₀) (chartSmoothLift n ξ v) v.t (by
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    apply sub_eq_zero.2
    change v.t^n = chartSmoothLift n ξ v (a₀)
    rw [chart_parameter,chartSmoothLift_frequency]
    calc
      _ = (v.t^n * (v.z : B)) * ↑(v.z⁻¹) := by simp [mul_assoc]
      _ = _ := congrArg (· * _) v.equation.symm)

private def chartCoverPoint (f : (T₀) →ₐ[A] B) : InfinityRootPoint B n (ξB) := by
  let g := f.comp (s₀)
  let t := f (AdjoinRoot.root (P₀))
  let z := Units.map g.toRingHom.toMonoidHom (z₀)
  have root : (AdjoinRoot.root (P₀))^n = algebraMap (S₀) (T₀) (a₀) := by
    apply sub_eq_zero.mp
    change (AdjoinRoot.mk (P₀)) X ^ n - (AdjoinRoot.mk (P₀)) (C (a₀)) = 0
    rw [← map_pow, ← map_sub]
    exact AdjoinRoot.mk_self
  have pow : t^n = g (a₀) := by
    change (f _)^n = _
    rw [← map_pow,root]; rfl
  have base : (ξB) = t^n * z := by
    rw [pow, chart_parameter]
    change (ξB) = ((ξB) * ↑(z⁻¹)) * (z : B)
    simp [mul_assoc]
  refine ⟨t,z,base,(chartOpenUnit_iff n ξ t z base).1 ?_⟩
  let h := g.toRingHom.comp (algebraMap (Polynomial A) (S₀))
  have hz : (z : B) = h X := by simp [z,h,infinityFrequencyUnit]
  have hξ : h (C ξ) = ξB := g.commutes ξ
  have invert := (IsLocalization.Away.algebraMap_isUnit (S := (S₀)) (d₀)).map g.toRingHom
  change IsUnit (h (d₀)) at invert
  simpa only [infinityOpenPolynomial, map_mul, map_sub, map_pow, ← hz, hξ] using invert

/-- The q-th root cover of the smooth principal open represents the
compactified phase equation on nonzero frequencies. -/
def infinityCoverPoints (p e : ℕ) [Fact p.Prime] [CharP B p] (hq : 2 ≤ p^e) :
    (InfinityCoverRing (p^e) ξ →ₐ[A] B) ≃ InfinityCoverPoint B (p^e) (ξB) :=
  Equiv.trans (Equiv.mk (chartCoverPoint (p^e) ξ) (chartCoverLift (p^e) ξ) (by
    intro f
    apply AdjoinRoot.algHom_ext'
    · apply IsLocalization.algHom_ext (Submonoid.powers (infinityOpenPolynomial (p^e) ξ))
      apply Polynomial.algHom_ext
      change chartCoverLift (p^e) ξ _ (AdjoinRoot.of _ (algebraMap _ _ X)) = _
      simp [chartCoverLift, chartSmoothLift,chartCoverPoint,infinityFrequencyUnit,IsLocalization.Away.lift_eq]
      rfl
    · simp [chartCoverLift,chartCoverPoint]) (by
    intro v
    apply InfinityRootPoint.ext
    · simp [chartCoverPoint,chartCoverLift]
    · apply Units.ext
      change chartCoverLift (p^e) ξ v (AdjoinRoot.of _ _) = _
      rw [chartCoverLift, AdjoinRoot.liftAlgHom_of]
      exact congrArg Units.val (chartSmoothLift_frequency (p^e) ξ v))) (infinityChartEquiv p e hq (ξB)).symm

/-- Changing a test algebra carries the represented reciprocal coordinates
to their ordinary images, including the frequency before the rescaling. -/
theorem infinityCoverPoints_natural (p e : ℕ) [Fact p.Prime] [CharP B p] (hq : 2 ≤ p^e)
    {D : Type} [CommRing D] [Algebra A D] [CharP D p]
    (g : B →ₐ[A] D) (f : InfinityCoverRing (p^e) ξ →ₐ[A] B) :
    (infinityCoverPoints ξ p e hq (g.comp f)).t = g (infinityCoverPoints ξ p e hq f).t ∧
    (infinityCoverPoints ξ p e hq (g.comp f)).y =
      Units.map g.toRingHom.toMonoidHom (infinityCoverPoints ξ p e hq f).y := by
  constructor
  · simp only [infinityCoverPoints, Equiv.trans_apply, infinityChartEquiv_symm_t]
    rfl
  · apply Units.ext
    change ((infinityCoverPoints ξ p e hq (g.comp f)).y : D) = g ((infinityCoverPoints ξ p e hq f).y : B)
    simp only [infinityCoverPoints, Equiv.trans_apply, infinityChartEquiv_symm_y, map_mul, map_sub, map_one, map_pow]
    rfl

end DimensionGrowth.Fourier
