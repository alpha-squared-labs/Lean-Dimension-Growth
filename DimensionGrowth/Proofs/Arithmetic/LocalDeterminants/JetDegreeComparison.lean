/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.JetHilbertCoefficients
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniformly absorb the lower-order terms in the determinant comparison.
The exponents on the box width, coefficient height and prime norm are
kept separate. Only the external height B incurs an arbitrarily small loss. -/

public noncomputable section
open Filter
namespace DimensionGrowth

private theorem jetLogError {C A J η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ B : ℝ in atTop, 3 ≤ B ∧ Real.log (3*B) ≤ B^η ∧
      8*A + C*(19+Real.log (Real.log (3*B))) + J*A < η*Real.log B := by
  let L := 8*A + C*(19+Real.log 2) + J*A
  have small := (isLittleO_log_rpow_atTop hη).def (by norm_num : 0 < (1/2:ℝ))
  have nested := Real.tendsto_log_atTop.eventually
    (Real.isLittleO_log_id_atTop.def (div_pos hη (by linarith : 0 < 2*C)))
  filter_upwards [eventually_ge_atTop (3:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_gt_atTop (2*L/η),small,nested] with B hb unit high s n
  have bp : 0 < B := by linarith
  rw [Real.norm_of_nonneg (zero_le_one.trans unit),Real.norm_of_nonneg (Real.rpow_nonneg bp.le _)] at s
  change ‖Real.log (Real.log B)‖ ≤ η/(2*C)*‖Real.log B‖ at n
  rw [Real.norm_of_nonneg (Real.log_nonneg unit),Real.norm_of_nonneg (zero_le_one.trans unit)] at n
  have logB : Real.log (3*B) ≤ 2*Real.log B := by
    rw [Real.log_mul (by norm_num) bp.ne']
    linarith only [Real.log_le_log (by norm_num) hb]
  have ll : Real.log (Real.log (3*B)) ≤ Real.log 2 + Real.log (Real.log B) := by
    rw [← Real.log_mul (by norm_num) (zero_lt_one.trans_le unit).ne']
    exact Real.log_le_log (Real.log_pos (by linarith)) logB
  refine ⟨hb,by linarith only [s,logB],?_⟩
  have half : C*Real.log (Real.log B) ≤ η/2*Real.log B := calc
    _ ≤ C*(η/(2*C)*Real.log B) := mul_le_mul_of_nonneg_left n hC.le
    _ = _ := by field_simp
  have last := (div_lt_iff₀ hη).mp high
  dsimp only [L] at last
  linarith only [last,half,mul_le_mul_of_nonneg_left ll hC.le]

/-- A logarithmic margin of η log B suffices in both dimensions, for
all permitted polynomially bounded parameters and all t ≥ B^η. -/
theorem jetDegree_logComparison {r e : ℕ} (shape : (r=3 ∧ e=3) ∨ (r=2 ∧ 2≤e ∧ e≤4))
    {C A J η : ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A) (hJ : 0 ≤ J) (hη : 0 < η) :
    ∀ᶠ B : ℝ in atTop, ∀ (t v : ℕ) (T M P γ : ℝ), e ≤ t → B^η ≤ t →
      1 ≤ T → T ≤ B^A → 1 ≤ M → M ≤ B^A → 1 ≤ P → P ≤ B^A →
      γ*(t:ℝ)^r - J*(t:ℝ)^(r-1) ≤ v →
      let a : ℝ := if r=3 then 1 else (e:ℝ)/2
      let b : ℝ := if r=3 then 1/6 else 1/2
      let c : ℝ := if r=3 then Real.sqrt 3 else (e:ℝ)^2/2
      a*Real.log T-b*Real.log M-γ*Real.log P+η*Real.log B ≤ c*Real.log t →
      let s := (t-e+r).choose r
      let m := (t+r).choose r-s
      jetBoxCoefficient r e t*Real.log T - s*Real.log M +
        C*((t:ℝ)*m+m*Real.log (2*t)+s + (t:ℝ)^r*Real.log (Real.log (3*B)) +
          (t:ℝ)^(r-1)*Real.log (3*B)) < c*t^r*Real.log t + v*Real.log P := by
  filter_upwards [jetLogError (A := A) (J := J) (zero_lt_one.trans_le hC) hη] with B hb
  intro t v T M P γ ht degree hT szT hM szM hP szP localGain a b c margin s m
  obtain ⟨base,logB,loss⟩ := hb
  let X := (t:ℝ)^r
  let Y := (t:ℝ)^(r-1)
  have ranks := otherPrime_rankBounds shape ht
  have tp : 0 < (t:ℝ) := by exact_mod_cast ranks.1
  have yp : 0 ≤ Y := pow_nonneg tp.le _
  have xp : 0 < X := pow_pos tp _
  have yt : Y*t = X := by dsimp only [Y,X]; rw [← pow_succ,Nat.sub_add_cancel ranks.2.1]
  obtain ⟨d,dens,smax,mmax⟩ := jetHilbert_leadingBounds shape ht
  change jetBoxCoefficient r e t ≤ a*X+4*Y at d
  change b*X-4*Y ≤ s at dens
  change (s:ℝ) ≤ 3*X at smax
  change (m:ℝ) ≤ 5*Y at mmax
  have logcap : Real.log B ≤ t := (Real.log_le_log (by linarith) (by linarith : B ≤ 3*B)).trans
    (logB.trans degree)
  have small (z : ℝ) (one : 1 ≤ z) (sz : z ≤ B^A) : Y*Real.log z ≤ A*X := by
    have hz := Real.log_le_log (zero_lt_one.trans_le one) sz
    rw [Real.log_rpow (by linarith)] at hz
    calc
      _ ≤ Y*(A*t) := mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_left logcap
        (zero_le_one.trans hA))) yp
      _ = A*X := by rw [← yt]; ring
  have mTimes : (t:ℝ)*m ≤ 5*X := by
    linarith only [mul_le_mul_of_nonneg_left mmax tp.le,yt]
  have mLog : (m:ℝ)*Real.log (2*t) ≤ 10*X := by
    linarith only [mul_le_mul_of_nonneg_left (Real.log_le_self (show 0 ≤ (2:ℝ)*t by positivity))
      (Nat.cast_nonneg m (α := ℝ)),mTimes]
  have Ylog : Y*Real.log (3*B) ≤ X := (mul_le_mul_of_nonneg_left (logB.trans degree) yp).trans_eq yt
  have error : (t:ℝ)*m+m*Real.log (2*t)+s+X*Real.log (Real.log (3*B))+Y*Real.log (3*B) ≤
    X*(19+Real.log (Real.log (3*B))) := by linarith only [mTimes,mLog,smax,Ylog]
  change γ*X-J*Y ≤ v at localGain
  change jetBoxCoefficient r e t*Real.log T - s*Real.log M +
    C*(_+_+_+X*Real.log (Real.log (3*B))+Y*Real.log (3*B)) < c*X*Real.log t+v*Real.log P
  linarith only [mul_le_mul_of_nonneg_right d (Real.log_nonneg hT),
    mul_le_mul_of_nonneg_right dens (Real.log_nonneg hM),
    small T hT szT,small M hM szM,mul_le_mul_of_nonneg_left error (zero_le_one.trans hC),
    mul_le_mul_of_nonneg_left margin xp.le,mul_lt_mul_of_pos_left loss xp,
    mul_le_mul_of_nonneg_right localGain (Real.log_nonneg hP),mul_le_mul_of_nonneg_left (small P hP szP) hJ]

end DimensionGrowth
