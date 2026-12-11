/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeFieldParameterRing
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierBoundedIntegralKummerCuts
public import Mathlib.Algebra.Category.Ring.Constructions

/-! The universal signed graph cell in characteristic ℓ, with a scalar
coordinate multiplying its phase. -/
@[expose] public noncomputable section
open MvPolynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {b m p : ℕ} (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val))
    (j : Fin m) (h : Fin p → Fin m) (ℓ : ℕ)
local notation "R₀" => Poly (IntegralPatternRing m b s) p
local notation "S" => Poly (primePhaseCoefficientRing (m := m) s ℓ) p
local notation "T" => integralSignedCellRing s m a j
local notation "J" => integralSignedCellIdeal s m a
local notation "D" => integralSignedCellDenominator s m a j
local notation "π" => integralSignedCellProjection s a j h
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)

local notation "α" => (CommRingCat.ofHom (MvPolynomial.map (σ := Fin p) (primePhaseCoefficientMap (m := m) s ℓ)) : CommRingCat.of (R₀) ⟶ CommRingCat.of (S))
local notation "γ" => (CommRingCat.ofHom ((principalEquationPolynomial (J) (D)).comp (rename (R := IntegralPatternRing m b s) h).toRingHom) : CommRingCat.of (R₀) ⟶ CommRingCat.of (T))

abbrev primeFieldSignedCellRing : CommRingCat := pushout (α) (γ)
local notation "A" => primeFieldSignedCellRing s a j h ℓ

abbrev primeFieldSignedCellInclusion : (T) →+* (A) := (pushout.inr (α) (γ)).hom
abbrev primeFieldSignedCellParameterMap : (S) →+* (A) := (pushout.inl (α) (γ)).hom

/-- The original parameters, all graph coefficients and the trace
multiplier form the exact base-change square of the integral cell. -/
theorem primeFieldSignedCell_square : IsPullback (sp (primeFieldSignedCellInclusion s a j h ℓ))
    (sp (primeFieldSignedCellParameterMap s a j h ℓ)) (π) (Spec.map (α)) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (IsPushout.of_hasPushout (α) (γ))).flip

/-- For each zero mask an actual point over the prime field survives
the base change, including the extra multiplier coordinate. -/
theorem primeFieldSignedCell_nontrivial [Fact ℓ.Prime] (odd : ℓ ≠ 2) : Nontrivial (A) := by
  classical
  let K := ZMod ℓ
  let F (i : Fin s.1.val) : Poly K m := if i ∈ a then 0 else 1
  have deg (i) : (F i).totalDegree ≤ b := by by_cases hi : i ∈ a <;> simp [F,hi]
  let θ := Marmon.specializeCoefficients F (b := b)
  let x : Vec K m := fun _ ↦ 1
  have pt : x ∈ principalEquationPoints (J) (D) θ := by
    apply (integralSignedCell_points s m a j θ x).mpr
    refine ⟨Ring.two_ne_zero (by simpa only [K,ringChar.eq (ZMod ℓ) ℓ] using odd),one_ne_zero,Finset.ext (fun i ↦ ?_)⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,eval₂_eq_eval_map]
    rw [show map θ (integralPatternTest s m i) = F i from integralPatternTest_specialize s F deg i]
    by_cases hi : i ∈ a <;> simp [F,hi]
  let t := principalEquationEvaluation (J) (D) θ ⟨x,pt⟩
  let v := eval₂Hom (primePhaseSpecialization s ℓ θ 1) (x ∘ h)
  have compat : v.comp (α).hom = t.comp (γ).hom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change v (map _ (C c)) = t (principalEquationPolynomial (J) (D) (rename h (C c)))
      dsimp only [t]
      rw [map_C,rename_C,principalEquationEvaluation_polynomial]
      simpa [v] using DFunLike.congr_fun (primePhaseSpecialization_coefficients s ℓ θ 1) c
    · intro i
      change v (map _ (X i)) = t (principalEquationPolynomial (J) (D) (rename h (X i)))
      dsimp only [t]
      rw [map_X,rename_X,principalEquationEvaluation_polynomial]
      simp [v]
  let square := IsPushout.of_hasPushout (α) (γ)
  let ev := square.desc (CommRingCat.ofHom v) (CommRingCat.ofHom t) (CommRingCat.hom_ext compat)
  exact ev.hom.domain_nontrivial

end DimensionGrowth.Fourier
