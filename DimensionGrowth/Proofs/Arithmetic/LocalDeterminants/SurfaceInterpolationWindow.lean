/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularPlanePrimeFamily
import Mathlib.Tactic

/-! For a fixed high-multiplicity interpolation degree, choose the prime
norms in a window of size B^(1/10) (1+log B). Its total log norm kills
the global interpolation minors and each individual prime clears the
smooth or low-multiplicity determinant budget at scale 64. -/

public noncomputable section
open NumberField Module
namespace DimensionGrowth

/-- All constants precede the height and the surface equation. The
interpolation degree t is fixed, independently of the surface degree. -/
theorem surface_fixedScaleInterpolationPrimes (K : Type) [Field K] [NumberField K]
    (t : ℕ) {A : ℝ} (aOne : 1≤A) :
    ∃ M≥(1:ℝ), ∀ B≥(2:ℝ), let Q := M*(1+Real.log B)*B^(1/10:ℝ)
      let s := (t+3).choose 3
      ∃ S : Finset (Ideal (𝓞 K)), (S.card:ℝ)≤Q ∧
        (∀ P∈S, P∈primeDyad K Q ∧ A<P.absNorm ∧
          4*(4*Real.log 2*(finrank ℚ K:ℝ)+Real.log A+Real.log B)<64*Real.log P.absNorm) ∧
        (s.factorial:ℝ)^finrank ℚ K*(A*B)^(t*s)<∏ P∈S, (P.absNorm:ℝ) := by
  obtain ⟨Q₀,qThree,select⟩ := primeDyad_thinAvoidDegree K
  let s := (t+3).choose 3
  let U := (s.factorial:ℝ)^finrank ℚ K*A^(t*s)
  let C := Real.log U+(t*s:ℕ)+1
  let c := 4*Real.log 2*(finrank ℚ K:ℝ)+Real.log A
  let M := max (max Q₀ (A+1)) (max (Real.exp (c+1)) (8*(C+1)))
  have aM : A<M := (lt_add_one _).trans_le ((le_max_right ..).trans (le_max_left ..))
  have qM : Q₀≤M := (le_max_left ..).trans (le_max_left ..)
  have eM : Real.exp (c+1)≤M := (le_max_left ..).trans (le_max_right ..)
  have cM : 8*(C+1)≤M := (le_max_right ..).trans (le_max_right ..)
  have mp := (zero_lt_one.trans_le aOne).trans aM
  have uOne : 1≤U := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by exact_mod_cast s.factorial_pos)) (one_le_pow₀ aOne)
  have ulog := Real.log_nonneg uOne
  have cp : 0≤c := by dsimp only [c]; positivity [Real.log_nonneg (show (1:ℝ)≤2 by norm_num),Real.log_nonneg aOne]
  have cPos : 0≤C := by dsimp only [C]; positivity
  refine ⟨M,aOne.trans aM.le,?_⟩
  intro B big Q _
  let L := 1+Real.log B
  let E := C*L
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have lb := Real.log_nonneg bo
  have lo : 1≤L := le_add_of_nonneg_right lb
  have lp := zero_lt_one.trans_le lo
  have br : 1≤B^(1/10:ℝ) := Real.one_le_rpow bo (by norm_num)
  have mq : M≤Q := (le_mul_of_one_le_right mp.le lo).trans
    (le_mul_of_one_le_right (mul_nonneg mp.le lp.le) br)
  have main : 8*(C+1)*L≤Q := (mul_le_mul_of_nonneg_right cM lp.le).trans
    (le_mul_of_one_le_right (mul_nonneg mp.le lp.le) br)
  have ep : 0≤E := mul_nonneg cPos lp.le
  have fits : E+(finrank ℚ K:ℝ)*Real.log (1:ℕ)<Q/8 := by
    simp only [Nat.cast_one,Real.log_one,mul_zero,add_zero]
    dsimp only [E]; linarith only [main,lo]
  obtain ⟨S,good,card,mass⟩ := select (by decide : 0<1) (qM.trans mq) ep fits
  have expBound : Real.exp (c+1)*B^(1/10:ℝ)≤Q := mul_le_mul_of_nonneg_right
    (eM.trans (le_mul_of_one_le_right mp.le lo)) (zero_le_one.trans br)
  have logBound : c+1+(1/10:ℝ)*Real.log B≤Real.log Q := by
    have h := Real.log_le_log (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos bp _)) expBound
    simpa only [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos bp _).ne',
      Real.log_exp,Real.log_rpow bp] using h
  have qp := mp.trans_le mq
  have normPos (P) (hP : P∈S) : 0<(P.absNorm:ℝ) := qp.trans_le (good P hP).1.2.2.1
  refine ⟨S,card.trans ?_,?_,?_⟩
  · dsimp only [E]; linarith only [main,ep,lo]
  · intro P hP
    have h := logBound.trans (Real.log_le_log qp (good P hP).1.2.2.1)
    refine ⟨(good P hP).1,aM.trans_le (mq.trans (good P hP).1.2.2.1),?_⟩
    change 4*(c+Real.log B)<_
    linarith only [h,lb,cp]
  · change (s.factorial:ℝ)^finrank ℚ K*(A*B)^(t*s)<_
    rw [mul_pow,←mul_assoc]
    change U*B^(t*s)<_
    apply (Real.log_lt_log_iff (mul_pos (zero_lt_one.trans_le uOne) (pow_pos bp _))
      (Finset.prod_pos normPos)).mp
    rw [Real.log_prod (s:=S) (fun P hP ↦ (normPos P hP).ne'),Real.log_mul
      (zero_lt_one.trans_le uOne).ne' (pow_pos bp _).ne',Real.log_pow]
    apply lt_of_le_of_lt _ mass
    have h := le_mul_of_one_le_right ulog lo
    have lbL : Real.log B≤L := le_add_of_nonneg_left zero_le_one
    have h' := mul_le_mul_of_nonneg_left lbL (Nat.cast_nonneg (t*s) (α:=ℝ))
    dsimp only [E,C]
    linarith only [h,h',lo]

end DimensionGrowth
