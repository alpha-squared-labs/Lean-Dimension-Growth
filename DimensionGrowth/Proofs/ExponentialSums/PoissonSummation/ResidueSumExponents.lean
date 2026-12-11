/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! The exponents after summing auxiliary components and residue classes
in the strong coefficient-height cutoff. The cost N of one ordinary conic or cubic remains a variable. -/

public noncomputable section
namespace DimensionGrowth

private theorem higherCost_scale {D L C u t w η : ℝ} (hD : 0 < D) (hL : 2 ≤ L) (hC : 0 < C)
    (ht : 0 ≤ t) (t1 : t ≤ 1) (hη : 0 < η) (m κ : ℕ) (sq : 2*u ≤ w) (mix : u+t*(1/(m:ℝ)) ≤ w) :
    ∃ A > (0:ℝ), ∀ B ≥ (2:ℝ), let U := D*B^u; let T := L*B^t
      C*(U^2+m*U*T^(1/(m:ℝ)))*(Real.log (3*T))^κ ≤ A*B^(w+η) := by
  obtain ⟨H,hH,logs⟩ := logPower_height_bound κ hη
  let p := 1/(m:ℝ)
  let A := C*(D^2+m*D*L^p)*(H*L^η)
  have lp : 0 < L := by linarith
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro B big U T
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  have width : 2 ≤ T := hL.trans (le_mul_of_one_le_right lp.le (Real.one_le_rpow one ht))
  have first : U^2 ≤ D^2*B^w := calc
    _ = D^2*B^(2*u) := by dsimp [U]; rw [mul_pow,← Real.rpow_mul_natCast bp.le]; push_cast; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one sq) (sq_nonneg _)
  have second : m*U*T^p ≤ (m*D*L^p)*B^w := calc
    _ = (m*D*L^p)*B^(u+t*p) := by
      dsimp only [U,T]; rw [Real.mul_rpow lp.le (Real.rpow_nonneg bp.le _),← Real.rpow_mul bp.le,Real.rpow_add bp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one mix) (by positivity)
  have logBound : (Real.log (3*T))^κ ≤ (H*L^η)*B^η := (logs T width).trans (calc
    H*T^η = (H*L^η)*B^(t*η) := by
      dsimp only [T]; rw [Real.mul_rpow lp.le (Real.rpow_nonneg bp.le _),← Real.rpow_mul bp.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by nlinarith)) (by positivity))
  have degree := mul_le_mul_of_nonneg_left (add_le_add first second) hC.le
  apply (mul_le_mul degree logBound (pow_nonneg (Real.log_nonneg (by linarith)) _) (by positivity)).trans_eq
  dsimp only [A]; rw [Real.rpow_add bp]; ring

theorem retainedClass_powerCosts {D L C Q η ζ : ℝ} (hD : 0 < D) (hL : 2 ≤ L) (hC : 0 < C)
    (hQ : 1 ≤ Q) (hη : 0 < η) (hz : 0 ≤ ζ) (loss : 2*ζ ≤ 3/44) (κ : ℕ) :
    ∃ A > (0:ℝ), ∀ B ≥ (2:ℝ), ∀ N : ℝ,
    let U := D*B^(1/11+η)
    let T := L*B^(5/11+ζ)
    let high (m : ℕ) := C*(U^2+m*U*T^(1/(m:ℝ)))*(Real.log (3*T))^κ
    U*3+high 2 ≤ A*B^(7/22+ζ+3*η) ∧
    U*(9+Q*B^(31/352+ζ/4+η)+N)+high 5 ≤ A*B^(2/11+ζ+3*η)+U*N := by
  let u := 1/11+η
  let t := 5/11+ζ
  let w₂ := 7/22+ζ+2*η
  let w₅ := 2/11+ζ+2*η
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have t1 : t ≤ 1 := by dsimp [t]; linarith
  obtain ⟨A₂,p₂,two⟩ := higherCost_scale (u := u) (w := w₂) hD hL hC ht t1 hη 2 κ
    (by dsimp [u,w₂]; linarith) (by dsimp [u,t,w₂]; norm_num; linarith)
  obtain ⟨A₅,p₅,five⟩ := higherCost_scale (u := u) (w := w₅) hD hL hC ht t1 hη 5 κ
    (by dsimp [u,w₅]; linarith) (by dsimp [u,t,w₅]; norm_num; linarith)
  refine ⟨3*D+A₂ + (9*D+D*Q+A₅),by have := zero_lt_one.trans_le hQ; positivity,?_⟩
  intro B big N U T high
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  have eq₂ : w₂+η = 7/22+ζ+3*η := by dsimp [w₂]; ring
  have eq₅ : w₅+η = 2/11+ζ+3*η := by dsimp [w₅]; ring
  have h₂ : high 2 ≤ A₂*B^(7/22+ζ+3*η) := eq₂ ▸ two B big
  have h₅ : high 5 ≤ A₅*B^(2/11+ζ+3*η) := eq₅ ▸ five B big
  have pQ := zero_lt_one.trans_le hQ
  constructor
  · have lin : U*3 ≤ (3*D)*B^(7/22+ζ+3*η) := by
      dsimp only [U]; rw [mul_right_comm,mul_comm D]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by linarith)) (by positivity)
    apply (add_le_add lin h₂).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · let v := 2/11+ζ+3*η
    have lin : U*9 ≤ (9*D)*B^v := by
      dsimp only [U]; rw [mul_right_comm,mul_comm D]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by dsimp [v]; linarith)) (by positivity)
    have qt : U*(Q*B^(31/352+ζ/4+η)) ≤ D*Q*B^v := calc
      _ = D*Q*B^((1/11+η)+(31/352+ζ/4+η)) := by
        dsimp only [U]; rw [Real.rpow_add bp (1/11+η) (31/352+ζ/4+η)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by dsimp [v]; linarith)) (by positivity)
    have extra : 0 ≤ (3*D+A₂)*B^v := by positivity
    change _ ≤ (3*D+A₂+(9*D+D*Q+A₅))*B^v+U*N
    linarith

/-- P² ordinary classes and O(P) exceptional classes at P ≍ B^(9/22).
The surviving low-degree term is proportional to B^(10/11+η) per point
of the uniform component bound N. -/
theorem retainedPrime_powerCost {B P D A G η ζ N : ℝ} (one : 1 ≤ B) (pp : 0 ≤ P)
    (cap : P ≤ 2*B^(9/22:ℝ)) (da : 0 ≤ D) (aa : 0 ≤ A) (ga : 0 ≤ G) (hN : 0 ≤ N) :
    9*P^2*(A*B^(2/11+ζ+3*η)+D*B^(1/11+η)*N) + G*P*(A*B^(7/22+ζ+3*η)) ≤
    (36*A+2*G*A)*B^(1+ζ+3*η) + 36*D*B^(10/11+η)*N := by
  have bp := zero_lt_one.trans_le one
  have square : P^2 ≤ 4*B^(9/11:ℝ) := (pow_le_pow_left₀ pp cap 2).trans_eq (by
    rw [mul_pow,← Real.rpow_mul_natCast bp.le]; norm_num)
  have ordinary := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left square (by norm_num : (0:ℝ) ≤ 9))
    (by positivity : 0 ≤ A*B^(2/11+ζ+3*η) + D*B^(1/11+η)*N)
  have exc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap ga)
    (by positivity : 0 ≤ A*B^(7/22+ζ+3*η))
  have ec : B^(8/11+ζ+3*η) ≤ B^(1+ζ+3*η) := Real.rpow_le_rpow_of_exponent_le one (by linarith)
  apply (add_le_add ordinary exc).trans
  calc
    _ = 36*A*B^(1+ζ+3*η)+36*D*B^(10/11+η)*N+(2*G*A)*B^(8/11+ζ+3*η) := by
      rw [show (1+ζ+3*η:ℝ) = 9/11+(2/11+ζ+3*η) by ring,Real.rpow_add bp (9/11) (2/11+ζ+3*η),
        show (10/11+η:ℝ) = 9/11+(1/11+η) by ring,Real.rpow_add bp (9/11) (1/11+η),
        show (8/11+ζ+3*η:ℝ) = 9/22+(7/22+ζ+3*η) by ring,Real.rpow_add bp (9/22) (7/22+ζ+3*η)]
      ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left ec (by positivity : 0 ≤ 2*G*A)]

end DimensionGrowth
