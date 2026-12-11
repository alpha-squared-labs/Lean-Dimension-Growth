/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusScalarPoints
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioSpatialTorusCoordinates
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBlockIntegral

/-! The spatial Cartesian charts over scalar values of the Laurent
coordinate and their original additive and quadratic coefficients. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.RatioLeray
open BettiIncidenceBaseChange DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k (LaurentPolynomial K)]
  [IsScalarTower k K (LaurentPolynomial K)]
local notation "R" => LaurentPolynomial K
local notation "T₁" => (LaurentPolynomial.T 1 : R)
local notation "ev" v:arg => LaurentPolynomial.eval₂ (algebraMap K K) v
local notation "lift" F:arg => MvPolynomial.map (LaurentPolynomial.C : K →+* (R)) F
local notation "sp" h:arg => Spec.map (CommRingCat.ofHom h)

def scalarTorusEval (v : Kˣ) : (R) →ₐ[k] K :=
  { (ev v) with
    commutes' := fun a ↦ by
      rw [IsScalarTower.algebraMap_apply k K (R)]
      exact LaurentPolynomial.eval₂_C _ _ _ }

theorem scalarTorusPolynomial_eval {n : ℕ} (v : Kˣ) (F : Poly K n) :
    MvPolynomial.map (ev v) (lift F) = F := by
  rw [MvPolynomial.map_map]
  have eq : (ev v).comp (LaurentPolynomial.C : K →+* (R)) = RingHom.id K :=
    RingHom.ext (fun a ↦ LaurentPolynomial.eval₂_C _ _ a)
  rw [eq,MvPolynomial.map_id]

theorem scalarTorusPlane_normal (K : Type) [Field K] (n : ℕ) :
    IsIntegrallyClosed (Poly (LaurentPolynomial K) n) := by
  have : IsIntegrallyClosed (LaurentPolynomial K) := isIntegrallyClosed_of_isLocalization (LaurentPolynomial K)
    (Submonoid.powers (Polynomial.X : Polynomial K)) (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)
  exact block_normal (LaurentPolynomial K) n

variable (P : Poly K 2) (w : Vec K 3) (v : Kˣ)
local notation "binary" => C (T₁) * (lift P) + (C (LaurentPolynomial.C (w 0))*X 0 + C (LaurentPolynomial.C (w 1))*X 1 : Poly (R) 2)
local notation "bin₁" => C (v:K) * P + (C (w 0)*X 0 + C (w 1)*X 1 : Poly K 2)
theorem binaryTorusScalar_phase : MvPolynomial.map (ev v) (binary) = (bin₁) := by
  rw [map_add,map_mul,map_add,map_mul,map_mul,MvPolynomial.map_C,MvPolynomial.map_C,MvPolynomial.map_C,
    MvPolynomial.map_X,MvPolynomial.map_X,scalarTorusPolynomial_eval,LaurentPolynomial.eval₂_T,zpow_one,
    LaurentPolynomial.eval₂_C,LaurentPolynomial.eval₂_C]
  rfl

section Principal
variable (D N : Poly K 2)
local notation "A₀" => Localization.Away (lift D)
local notation "A₁" => Localization.Away D
local notation "j₀" => algebraMap (Poly (R) 2) (A₀)
local notation "j₁" => algebraMap (Poly K 2) (A₁)
def principalTorusScalar (v : Kˣ) : (A₀) →ₐ[k] (A₁) :=
  { principalChartMap (MvPolynomial.map (ev v)) (lift D) D (scalarTorusPolynomial_eval v D) with
    commutes' := fun a ↦ by
      rw [IsScalarTower.algebraMap_apply k (Poly (R) 2) (A₀),IsScalarTower.algebraMap_apply k (Poly K 2) (A₁)]
      change principalChartMap _ _ _ _ ((j₀) (C (algebraMap k (R) a))) = (j₁) (C (algebraMap k K a))
      rw [principalChartMap_apply,MvPolynomial.map_C]
      exact congrArg (fun b ↦ (j₁) (C b)) ((scalarTorusEval (k:=k) v).commutes a) }
local notation "φ" => principalTorusScalar (k:=k) D v

theorem principalTorusScalar_square :
    IsPullback (sp (φ).toRingHom) (Spec.algebraMap K (A₁)) (chartProjection (lift D)) (sp (ev v)) := by
  rw [←chartProjection_eq D]
  exact (principalChartMap_isPullback (MvPolynomial.map (ev v)) (lift D) D (scalarTorusPolynomial_eval v D)).paste_vert
    (isPullback_SpecMap_of_isPushout _ _ _ _ (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map (ev v) (Fin 2))).flip

theorem principalTorusScalar_coefficients :
    (φ) ((j₀) (lift D)) = (j₁) D ∧
    (φ) (chartFraction (lift D) (C (T₁) * (lift N))) = chartFraction D (C (v:K) * N) := by
  have mk (P : Poly (R) 2) : (φ) ((j₀) P) = (j₁) (MvPolynomial.map (ev v) P) :=
    principalChartMap_apply (MvPolynomial.map (ev v)) (lift D) D (scalarTorusPolynomial_eval v D) P
  have hd := (mk (lift D)).trans (congrArg (j₁) (scalarTorusPolynomial_eval v D))
  refine ⟨hd,(IsLocalization.Away.algebraMap_isUnit (S:=A₁) D).mul_left_cancel ?_⟩
  rw [←hd,←map_mul,chartFraction_equation,mk,hd,chartFraction_equation,map_mul,MvPolynomial.map_C,
    scalarTorusPolynomial_eval,LaurentPolynomial.eval₂_T,zpow_one]
end Principal
end DimensionGrowth.RatioLeray
