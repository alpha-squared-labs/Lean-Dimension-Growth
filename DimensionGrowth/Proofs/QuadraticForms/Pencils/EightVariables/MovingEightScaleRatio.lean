/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.UnivariatePolynomialWeil
public import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanWeilBound
import Mathlib.Tactic

/-! The free scale on a singular pencil direction in the moving-pencil count in eight effective
variables. Fixing the product of the scalar sum and the scale makes the ratio phase a polynomial
of degree at most four. -/

public noncomputable section
open Polynomial Finset
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

private theorem ratioQuartic (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (u v l : k) (active : u ≠ 0 ∨ v ≠ 0 ∨ l ≠ 0) :
    ‖∑ r : k, ψ (u*(r*(1-r))^2 + v*(r*(1-r)) - l*r)‖ ≤ 3*Real.sqrt (residueSize k) := by
  let f : k[X] := C u*X^4 + C (-2*u)*X^3 + C (u-v)*X^2 + C (v-l)*X
  have eq (r : k) : u*(r*(1-r))^2 + v*(r*(1-r)) - l*r = f.eval r := by
    simp [f]; ring
  have degree : f.natDegree=4 ∨ f.natDegree=2 ∨ f.natDegree=1 := by
    rcases eq_or_ne u 0 with rfl | hu
    · rcases eq_or_ne v 0 with rfl | hv
      · have hl : l ≠ 0 := by simpa using active
        simp [f,hl]
      · right; left
        simp only [f,zero_mul,mul_zero,zero_sub,map_zero,zero_add]
        compute_degree
        all_goals grind
    · left
      dsimp only [f]
      compute_degree
      all_goals grind
  have two : (2:k) ≠ 0 := Ring.two_ne_zero odd
  have prime : (f.natDegree:k) ≠ 0 := by
    obtain h|h|h := degree
    · simpa [h,show (4:k)=2*2 by norm_num] using mul_ne_zero two two
    · simpa [h] using two
    · simp [h]
  simp_rw [eq]
  apply (polynomialPhase_weilBound ψ nt f prime).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show f.natDegree-1 ≤ 3 by omega)) (Real.sqrt_nonneg _)

/-- The original double sum before the substitution `s = σ*λ`.
The optional endpoint cut is evaluated on the original ratio and scale. -/
@[expose] def movingEightScalePairSum (ψ : AddChar k ℂ) (U c a d l : k)
    (weight : k → ℂ) (keep : k → k → Prop) : ℂ :=
  ∑ r : k, ∑ x : k, if r ≠ 0 ∧ r ≠ 1 ∧ x ≠ 0 ∧ keep r x then
    let σ := U/(r*(1-r))
    weight (σ*x) * ψ (σ*c*x^3 + a*x + d/(σ*x) - l*r) else 0

private theorem movingScale_reindex (ψ : AddChar k ℂ) (U c a d l : k) (unit : U ≠ 0)
    (weight : k → ℂ) (keep : k → k → Prop) :
    movingEightScalePairSum ψ U c a d l weight keep =
      ∑ s : k, if s=0 then 0 else weight s * ψ (d/s) *
        ∑ r : k, if r ≠ 0 ∧ r ≠ 1 ∧ keep r (s*(r*(1-r))/U) then
          ψ ((c*s^3/U^2)*(r*(1-r))^2 + (a*s/U)*(r*(1-r)) - l*r) else 0 := by
  classical
  let val (r x : k) : ℂ := if r ≠ 0 ∧ r ≠ 1 ∧ x ≠ 0 ∧ keep r x then
    let σ := U/(r*(1-r))
    weight (σ*x) * ψ (σ*c*x^3 + a*x + d/(σ*x) - l*r) else 0
  let g (s r : k) : ℂ := if r ≠ 0 ∧ r ≠ 1 ∧ keep r (s*(r*(1-r))/U) then
    ψ ((c*s^3/U^2)*(r*(1-r))^2 + (a*s/U)*(r*(1-r)) - l*r) else 0
  have changeScale (r : k) : (∑ x : k, val r x) =
      ∑ s : k, if s=0 then 0 else weight s * ψ (d/s) * g s r := by
    by_cases hr : r=0 ∨ r=1
    · obtain rfl|rfl := hr <;> simp [val,g]
    push Not at hr
    have nr := mul_ne_zero hr.1 (sub_ne_zero.mpr hr.2.symm)
    let z := r*(1-r)/U
    have nz : z ≠ 0 := div_ne_zero nr unit
    calc
      _ = ∑ s : k, val r (z*s) := (Equiv.sum_comp (Equiv.mulLeft₀ z nz) (val r)).symm
      _ = _ := by
        apply sum_congr rfl
        intro s _
        by_cases zero : s=0
        · simp [zero,val]
        have offset : z*s = s*(r*(1-r))/U := by dsimp [z]; ring
        have scaled : U/(r*(1-r))*(z*s)=s := by dsimp [z]; field_simp [nr]; exact div_self nr
        by_cases mask : keep r (z*s)
        · have mask' : r ≠ 0 ∧ r ≠ 1 ∧ z*s ≠ 0 ∧ keep r (z*s) := ⟨hr.1,hr.2,mul_ne_zero nz zero,mask⟩
          have kept : r ≠ 0 ∧ r ≠ 1 ∧ keep r (s*(r*(1-r))/U) := ⟨hr.1,hr.2,offset ▸ mask⟩
          simp only [val,g,ite_eq_left mask',ite_eq_right zero,ite_eq_left kept,scaled]
          rw [mul_assoc (weight s),←AddChar.map_add_eq_mul]
          apply congrArg (fun x ↦ weight s * ψ x)
          rw [offset]
          field_simp [hr.1,sub_ne_zero.mpr hr.2.symm]
          ring
        · have no : ¬(r ≠ 0 ∧ r ≠ 1 ∧ z*s ≠ 0 ∧ keep r (z*s)) := fun h ↦ mask h.2.2.2
          have no' : ¬(r ≠ 0 ∧ r ≠ 1 ∧ keep r (s*(r*(1-r))/U)) := fun h ↦ mask (offset.symm ▸ h.2.2)
          simp only [val,g,ite_eq_right no,ite_eq_right zero,ite_eq_right no',mul_zero]
  change (∑ r : k, ∑ x : k, val r x) = _
  simp_rw [changeScale]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro s _
  by_cases zero : s=0 <;> simp [zero,g,mul_sum]

/-- The two omitted ratios and the failed endpoint tests in the
`s = σ*λ` fibre. -/
@[expose] def movingScaleExcluded (U : k) (keep : k → k → Prop) (s : k) : Finset k :=
  univ.filter fun r ↦ ¬(r ≠ 0 ∧ r ≠ 1 ∧ keep r (s*(r*(1-r))/U))

omit [Field k] in
private theorem ratioMaskError (good : k → Prop) [DecidablePred good] (f : k → ℂ)
    (norms : ∀ r, ‖f r‖ ≤ 1) :
    ‖(∑ r : k, if good r then f r else 0) - ∑ r : k, f r‖ ≤ (univ.filter fun r ↦ ¬good r).card := by
  rw [←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ r : k, if ¬good r then (1:ℝ) else 0 := Finset.sum_le_sum fun r _ ↦ by
      by_cases h : good r <;> simp [h,norms r]
    _ = _ := by rw [←sum_filter]; simp

private theorem movingScale_fullApprox (ψ : AddChar k ℂ) (U c a d l : k) (unit : U ≠ 0)
    (weight : k → ℂ) (hw : ∀ s, ‖weight s‖ ≤ 1) (keep : k → k → Prop) (m : ℕ)
    (mask : ∀ s ≠ 0, (movingScaleExcluded U keep s).card ≤ m) :
    ‖movingEightScalePairSum ψ U c a d l weight keep -
      ∑ s : k, if s=0 then 0 else weight s * ψ (d/s) *
        ∑ r : k, ψ ((c*s^3/U^2)*(r*(1-r))^2 + (a*s/U)*(r*(1-r)) - l*r)‖ ≤ residueSize k*m := by
  classical
  rw [movingScale_reindex ψ U c a d l unit,←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _s : k, (m:ℝ) := sum_le_sum fun s _ ↦ by
      by_cases z : s=0
      · simp [z]
      rw [ite_eq_right z,ite_eq_right z,←mul_sub,norm_mul,norm_mul,AddChar.norm_apply,mul_one]
      have error := ratioMaskError (fun r ↦ r ≠ 0 ∧ r ≠ 1 ∧ keep r (s*(r*(1-r))/U))
        (fun r ↦ ψ ((c*s^3/U^2)*(r*(1-r))^2 + (a*s/U)*(r*(1-r)) - l*r)) (fun _ ↦ (AddChar.norm_apply ..).le)
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw s)).trans (error.trans (Nat.cast_le.mpr (mask s z)))
    _ = _ := by simp [residueSize]

/-- A bound on the original double sum for each nonzero fixed `U`, uniform
in the inverse-phase coefficient `d`. The twist can be any bounded function
of the product `σ*λ`, including the quadratic Gauss factor at odd rank. -/
theorem movingEight_scaleRatioBound (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (U c a d l : k) (unit : U ≠ 0) (active : c ≠ 0 ∨ a ≠ 0 ∨ l ≠ 0)
    (weight : k → ℂ) (hw : ∀ s, ‖weight s‖ ≤ 1) (keep : k → k → Prop) (m : ℕ)
    (mask : ∀ s ≠ 0, (movingScaleExcluded U keep s).card ≤ m) :
    ‖movingEightScalePairSum ψ U c a d l weight keep‖ ≤ residueSize k*(m+3*Real.sqrt (residueSize k)) := by
  classical
  have error := movingScale_fullApprox ψ U c a d l unit weight hw keep m mask
  apply (norm_le_norm_sub_add ..).trans
  rw [mul_add]
  apply add_le_add error
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _s : k, 3*Real.sqrt (residueSize k) := sum_le_sum fun s _ ↦ by
      by_cases z : s=0
      · simp [z]
      rw [ite_eq_right z,norm_mul,norm_mul,AddChar.norm_apply,mul_one]
      apply (mul_le_of_le_one_left (norm_nonneg _) (hw s)).trans
      apply ratioQuartic ψ nt odd
      rcases active with h|h|h
      · exact Or.inl (div_ne_zero (mul_ne_zero h (pow_ne_zero _ z)) (pow_ne_zero _ unit))
      · exact Or.inr (Or.inl (div_ne_zero (mul_ne_zero h z) unit))
      · exact Or.inr (Or.inr h)
    _ = _ := by simp [residueSize]

/-- When the ratio polynomial is constant, the remaining one-variable
sum is the ordinary reciprocal Gauss sum on the original residue field. -/
theorem movingEight_flatScaleRatio (ψ : AddChar k ℂ) (U d : k) (unit : U ≠ 0)
    (weight : k → ℂ) (hw : ∀ s, ‖weight s‖ ≤ 1) (keep : k → k → Prop) (m : ℕ)
    (mask : ∀ s ≠ 0, (movingScaleExcluded U keep s).card ≤ m) :
    ‖movingEightScalePairSum ψ U 0 0 d 0 weight keep -
      (Fintype.card k:ℂ) * ∑ s : k, if s=0 then 0 else weight s * ψ (d/s)‖ ≤ residueSize k*m := by
  classical
  have full := movingScale_fullApprox ψ U 0 0 d 0 unit weight hw keep m mask
  simp only [zero_mul,zero_div,zero_add,sub_zero,AddChar.map_zero_eq_one,sum_const,card_univ,nsmul_eq_mul,mul_one] at full
  convert full using 3
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  split_ifs <;> ring

/-- At odd rank every completed free-scale pair has a square-root saving.
At even rank the full term can occur only if all four coefficients vanish. -/
theorem movingEight_scaleRatioRows (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (U c a d l : k) (unit : U ≠ 0) (R : ℕ) (keep : k → k → Prop) (m : ℕ)
    (mask : ∀ s ≠ 0, (movingScaleExcluded U keep s).card ≤ m) :
    let S := movingEightScalePairSum ψ U c a d l (fun s ↦ (quadraticChar k s : ℂ)^R) keep
    (c ≠ 0 ∨ a ≠ 0 ∨ l ≠ 0 ∨ d ≠ 0 ∨ Odd R → ‖S‖ ≤ residueSize k*(m+3*Real.sqrt (residueSize k))) ∧
    (c=0 → a=0 → l=0 → d=0 → Even R → ‖S-(Fintype.card k:ℂ)*(Fintype.card k-1)‖ ≤ residueSize k*m) := by
  classical
  let w (s : k) := (quadraticChar k s : ℂ)^R
  have hw (s : k) : ‖w s‖ ≤ 1 := by
    dsimp only [w]
    rw [norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    rcases quadraticChar_isQuadratic k s with h | h | h <;> rw [h] <;> norm_num
  let Z (d : k) := ∑ s : k, if s=0 then 0 else w s * ψ (d/s)
  have scalar (b : k) : (b ≠ 0 ∨ Odd R → ‖Z b‖ ≤ 2*Real.sqrt (residueSize k)) ∧
      (b=0 → Even R → Z b = Fintype.card k - 1) := by
    simpa [Z,w] using (quadraticAndScalarSums_proved k ψ nt odd).2 0 b R
  dsimp only
  constructor
  · intro active
    by_cases poly : c ≠ 0 ∨ a ≠ 0 ∨ l ≠ 0
    · exact movingEight_scaleRatioBound ψ nt odd U c a d l unit poly w hw keep m mask
    push Not at poly
    obtain ⟨rfl,rfl,rfl⟩ := poly
    have scale := (scalar d).1 (by simpa using active)
    have approx := movingEight_flatScaleRatio ψ U d unit w hw keep m mask
    apply (norm_le_norm_sub_add _ ((Fintype.card k:ℂ)*Z d)).trans
    rw [mul_add,norm_mul,Complex.norm_natCast]
    exact add_le_add approx (mul_le_mul_of_nonneg_left (scale.trans (by linarith [Real.sqrt_nonneg (residueSize k)]))
      (Nat.cast_nonneg _))
  · rintro rfl rfl rfl rfl even
    have approx := movingEight_flatScaleRatio ψ U 0 unit w hw keep m mask
    rwa [show (∑ s : k, if s=0 then 0 else w s * ψ (0/s)) = _ from (scalar 0).2 rfl even] at approx

end DimensionGrowth
