/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibilityLifts
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights

/-! Archimedean bounds on the flag numerator and the divisor.
The free quotient coordinates are allowed to fill their entire
rectangular box, including tails with no original representative. -/

public noncomputable section
open MvPolynomial Module NumberField
namespace DimensionGrowth

/-- Integral coefficients of one original hyperplane equation. -/
theorem flagHyperplaneRows (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ H : Submodule K (Vec K n), finrank K H + 1 = n →
      ∃ y : Module.Dual K (Vec K n), LinearMap.ker y = H ∧
        ∀ i, HouseBound (y (Pi.single i 1)) (C*planeHeight H) := by
  obtain ⟨C,hC,normals⟩ := shortVertexImageWidths K n 1
  refine ⟨C,hC,?_⟩
  intro H rank
  obtain ⟨q,w,_,ker,unit,vol,box⟩ := normals H (by have := coordinateAnnihilator_rank H; omega)
  let y := (LinearMap.proj (0 : Fin 1)).comp q
  refine ⟨y,?_,fun j ↦ ?_⟩
  · rw [←ker]
    ext x
    change q x 0 = 0 ↔ q x = 0
    exact ⟨fun h ↦ funext fun i ↦ by change q x i = 0; simpa only [Subsingleton.elim i 0] using h,
      fun h ↦ congrFun h 0⟩
  · have axis : Pi.single j (1:K) ∈ integralBox K n 1 := by
      constructor
      · intro l; by_cases e : l = j <;> simp [e,Pi.single_eq_of_ne,isIntegral_zero,isIntegral_one]
      · intro l v; by_cases e : l = j <;> simp [e,Pi.single_eq_of_ne,zero_pow finrank_pos.ne']
    have bound := box 1 le_rfl axis 0
    change integralWidth _ (w 0*1) at bound
    rw [mul_one] at bound
    exact (HouseBound.of_width bound (unit 0)).mono ((flagWidth_le_product unit 0).trans vol)

theorem flagLinearHouseExponent (n : ℕ) (a t : ℝ) :
    ∃ p ≥ (1:ℝ), ∀ B ≥ (2:ℝ), ∀ (K : Type) [Field K] [NumberField K]
      (f : Module.Dual K (Vec K n)) (x : Vec K n),
      (∀ i, HouseBound (f (Pi.single i 1)) (B^a)) → (∀ i, HouseBound (x i) (B^t)) →
      HouseBound (f x) (B^p) := by
  obtain ⟨p,hp,cap⟩ := constant_times_power_bound n (t+a)
  refine ⟨p,hp,?_⟩
  intro B hB K _ _ f x rows point
  have axis (i : Fin n) : (fun j : Fin n ↦ if i = j then (1:K) else 0) = Pi.single i 1 := by
    funext j
    simp [Pi.single_apply,eq_comm]
  rw [LinearMap.pi_apply_eq_sum_univ f]
  simp only [axis,smul_eq_mul]
  apply (HouseBound.sum_const Finset.univ (fun i _ ↦ (point i).mul (rows i))).mono
  simpa only [Finset.card_univ,Fintype.card_fin,Real.rpow_add (by linarith : 0 < B)] using cap B hB

/-- All relevant scalar values have polynomial house; the constants
precede the polynomial, plane, lifts, and box. -/
theorem flagDivisibilityHouseBounds (K : Type) [Field K] [NumberField K] (n b d : ℕ) (a : ℝ) (ha : 1 ≤ a) :
    ∃ p ≥ (1:ℝ), ∀ B ≥ (2:ℝ), ∀ (P : Poly K n) (w : Vec ℝ (b+1))
      (y : Module.Dual K (Vec K n)) (L : Vec K (b+1) →ₗ[K] Vec K n),
      P.IsHomogeneous d → (∀ e ∈ P.support, HouseBound (P.coeff e) (B^a)) →
      (∀ i, 1 ≤ w i ∧ w i ≤ B^a) → (∀ j, HouseBound (y (Pi.single j 1)) (B^a)) →
      (∀ i j, HouseBound (L (Pi.single i 1) j) (B^a)) →
      let u := L (Pi.single 0 1)
      let E := linearPullback ((flagTransverseMap y u).comp (L.comp flagTailLift)) P
      HouseBound (y u) (B^p) ∧ (∀ x ∈ integralBox K n B, HouseBound (y x) (B^p)) ∧
        ∀ z ∈ rectBox (fun i ↦ w i.succ*B), HouseBound (eval z E) (B^p) := by
  obtain ⟨s,_,sumL⟩ := flagLinearHouseExponent (b+1) a (a+1)
  obtain ⟨t,_,sumY⟩ := flagLinearHouseExponent n a a
  obtain ⟨r,_,sumYL⟩ := flagLinearHouseExponent n a s
  let m := max (t+s) (r+a)
  obtain ⟨h,hh,diffCap⟩ := constant_times_power_bound 2 m
  obtain ⟨p,hp,evalCap⟩ := constant_times_power_bound ((n+d-1).choose d) (a+h*d)
  refine ⟨max t p,hp.trans (le_max_right ..),?_⟩
  intro B hB P w y L hom coeff width rows cols u E
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have exp {i j : ℝ} (le : i ≤ j) := Real.rpow_le_rpow_of_exponent_le (x := B) bo le
  have yu : HouseBound (y u) (B^t) := sumY B hB K y u rows (cols 0)
  refine ⟨yu.mono (exp (le_max_left ..)),fun x hx ↦ ?_,fun z hz ↦ ?_⟩
  · have H (i) := HouseBound.of_width (show integralWidth (x i) B from ⟨hx.1 i,hx.2 i⟩) bo
    exact (sumY B hB K y x rows (fun i ↦ (H i).mono ((Real.rpow_one B).symm.le.trans (exp ha)))).mono
      (exp (le_max_left ..))
  · let z' := flagTailLift z
    have zh (i) : HouseBound (z' i) (B^(a+1)) := by
      cases i using Fin.cases with
      | zero => exact ⟨isIntegral_zero,fun v ↦ (map_zero v  : v (0:K) = 0) ▸ Real.rpow_nonneg bp.le _⟩
      | succ i =>
        apply (HouseBound.of_width (hz i) (one_le_mul_of_one_le_of_one_le (width _).1 bo)).mono
        rw [Real.rpow_add bp,Real.rpow_one]
        exact mul_le_mul_of_nonneg_right (width _).2 bp.le
    have lv (i) : HouseBound (L z' i) (B^s) :=
      sumL B hB K ((LinearMap.proj i).comp L) z' (fun j ↦ cols j i) zh
    have yv := sumYL B hB K y (L z') rows lv
    have transverse (i) : HouseBound ((flagTransverseMap y u (L z')) i) (B^h) := by
      apply ((yu.mul (lv i)).sub (yv.mul (cols 0 i))).mono
      rw [← Real.rpow_add bp,← Real.rpow_add bp]
      exact (add_le_add (exp (le_max_left (t+s) (r+a))) (exp (le_max_right (t+s) (r+a)))).trans
        (by simpa only [two_mul,m] using diffCap B hB)
    rw [show E = linearPullback ((flagTransverseMap y u).comp (L.comp flagTailLift)) P from rfl,eval_linearPullback]
    apply (homogeneousEval_house hom (Real.rpow_nonneg bp.le a) (pow_nonneg (Real.rpow_nonneg bp.le h) d)
      coeff _ transverse).mono
    calc
      _ = ((n+d-1).choose d:ℝ)*B^(a+h*d) := by rw [Real.rpow_add bp,Real.rpow_mul_natCast bp.le,mul_assoc]
      _ ≤ B^p := evalCap B hB
      _ ≤ _ := exp (le_max_right ..)

end DimensionGrowth
