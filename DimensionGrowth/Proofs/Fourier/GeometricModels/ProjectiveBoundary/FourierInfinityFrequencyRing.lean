/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityFiniteCover
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityChartPoints

/-! Variable invertible frequency on the finite compactified chart of
Katz–Laumon, Theorem 2.4.1, pp. 157–159. -/

public noncomputable section
open Polynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable (A : Type) [CommRing A]

abbrev InfinityFrequencyRing := Localization.Away (X : A[X])

@[expose] def infinityOrdinaryFrequency : (InfinityFrequencyRing A)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := InfinityFrequencyRing A) (X : A[X])).unit

variable {A} (n : ℕ) (ξ : A)
local notation "R" => InfinityFrequencyRing A
local notation "y" => infinityOrdinaryFrequency A
local notation "ξ₀" => algebraMap A (R) ξ
local notation "P" => infinityFinitePolynomial n (ξ₀) (y)
abbrev InfinityVariableFiniteRing := AdjoinRoot (P)
local notation "T" => InfinityVariableFiniteRing n ξ
local notation "t" => AdjoinRoot.root (P)
local notation "j" => IsScalarTower.toAlgHom A (R) (T)
local notation "yT" => Units.map (j).toRingHom.toMonoidHom (y)
variable {B : Type} [CommRing B] [Algebra A B]

private def frequencyLift (b : Bˣ) : (R) →ₐ[A] B :=
  IsLocalization.Away.liftAlgHom (S := (R)) X (f := aeval (b : B)) (by simp)

private theorem frequencyLift_val (b : Bˣ) : frequencyLift (A := A) b (↑(y)) = (b:B) := by
  simp [frequencyLift,infinityOrdinaryFrequency,IsLocalization.Away.lift_eq]

private def variablePoint (f : (T) →ₐ[A] B) : InfinityCoverPoint B n (algebraMap A B ξ) := by
  let g := f.comp (j)
  let u := Units.map g.toRingHom.toMonoidHom (y)
  let pt := infinityFinitePoints n (ξ₀) (y) (AlgHom.id (R) (T))
  refine ⟨f (t), u, ?_⟩
  have eq := congrArg f pt.val.equation
  have root : pt.val.t = (t) := infinityFinitePoints_t ..
  rw [root,pt.property,map_mul,map_sub,map_one,map_pow,map_mul,map_pow] at eq
  change f (algebraMap (R) (T) (ξ₀)) * (1 - f (t)^(n-1)) = f (t)^n * (u:B) at eq
  simpa only [← IsScalarTower.algebraMap_apply,AlgHom.commutes] using eq

private def variableLift (v : InfinityCoverPoint B n (algebraMap A B ξ)) : (T) →ₐ[A] B := by
  let g := frequencyLift (A := A) v.y
  have yu : Units.map g.toRingHom.toMonoidHom (y) = v.y := Units.ext (frequencyLift_val v.y)
  refine AdjoinRoot.liftAlgHom (P) g v.t ?_
  have invs : g (↑((y)⁻¹)) = (↑(v.y⁻¹) : B) := congrArg (fun z : Bˣ => (↑(z⁻¹) : B)) yu
  simp only [infinityFinitePolynomial, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
    eval₂_one, sub_eq_zero]
  change v.t^n = g ((ξ₀) * ↑((y)⁻¹)) * (1-v.t^(n-1))
  rw [map_mul,g.commutes,invs]
  calc
    v.t^n = (v.t^n * (v.y:B)) * ↑(v.y⁻¹) := by rw [mul_assoc,Units.mul_inv,mul_one]
    _ = _ := by rw [← v.equation]; ring

private theorem variableLift_root (v : InfinityCoverPoint B n (algebraMap A B ξ)) :
    variableLift n ξ v (t) = v.t := AdjoinRoot.liftAlgHom_root ..

private theorem variableLift_frequency (v : InfinityCoverPoint B n (algebraMap A B ξ)) :
    variableLift n ξ v (j (↑(y))) = (v.y:B) := by
  change AdjoinRoot.liftAlgHom (P) _ _ _ (AdjoinRoot.of _ _) = _
  rw [AdjoinRoot.liftAlgHom_of]
  exact frequencyLift_val v.y

/-- The finite algebra over the Laurent frequency ring represents the raw
reciprocal points with variable frequency on every test algebra. -/
def infinityVariablePoints : ((T) →ₐ[A] B) ≃ InfinityCoverPoint B n (algebraMap A B ξ) where
  toFun := variablePoint n ξ
  invFun := variableLift n ξ
  left_inv f := by
    apply AdjoinRoot.algHom_ext'
    · apply IsLocalization.algHom_ext (Submonoid.powers (X : A[X]))
      apply Polynomial.algHom_ext
      change variableLift n ξ _ (j (↑(y))) = _
      exact variableLift_frequency n ξ _
    · exact variableLift_root n ξ _
  right_inv v := by
    apply InfinityCoverPoint.ext
    · exact variableLift_root n ξ v
    · exact Units.ext (variableLift_frequency n ξ v)

theorem infinityVariablePoints_natural {D : Type} [CommRing D] [Algebra A D]
    (g : B →ₐ[A] D) (f : (T) →ₐ[A] B) :
    (infinityVariablePoints n ξ (g.comp f)).t = g (infinityVariablePoints n ξ f).t ∧
    (infinityVariablePoints n ξ (g.comp f)).y = Units.map g.toRingHom.toMonoidHom (infinityVariablePoints n ξ f).y :=
  ⟨rfl,Units.ext rfl⟩

end DimensionGrowth.Fourier
