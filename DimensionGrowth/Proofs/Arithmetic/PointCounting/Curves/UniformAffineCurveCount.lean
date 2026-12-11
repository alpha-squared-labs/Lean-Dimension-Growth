/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineProjectedCurveCover
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.SmallDegreeAffinePlaneCover
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.UniformProjectiveCurveCount
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.NongeometricCurvePoints
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! The affine curve estimate of Binyamini–Cluckers–Kato, Corollary 12,
for every original embedding and relative integral box over a number field. -/

public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- In the logarithmic degree range a chart-preserving projection can
enlarge the box by exp(Eδ). Its 1/δ power costs only the fixed factor exp E. -/
theorem variableDegreeAffine_lowDegreeCount (K : Type) [Field K] [NumberField K] (N : ℕ)
    (D : ℝ) (dOne : 1≤D) :
    ∃ C≥(1:ℝ), ∀ {δ : ℕ} (I : Ideal (Poly K (N+1))) (B : ℝ), IsProjectiveIdeal I →
      DimDegree I 1 δ → 2≤δ → 2≤B → (δ:ℝ)≤D*(1+Real.log B) →
      CardBound {x : Vec K N | x∈integralBox K N B ∧ Fin.snoc x 1∈zeroLocus K I}
        (C*δ^2*B^(1/(δ:ℝ))*(Real.log (3*B))^9) := by
  obtain ⟨C,cOne,cover⟩ := smallDegreeAffinePlane_coverCost K
  let c : ℝ := (N+1:ℕ)
  let d := finrank ℚ K
  let E := 1+(d:ℝ)*c
  let U := 1+E*D
  let P := C*Real.exp E*U^9
  have cp : 0≤c := Nat.cast_nonneg _
  have dp : 0≤(d:ℝ) := Nat.cast_nonneg _
  have eOne : 1≤E := le_add_of_nonneg_right (mul_nonneg dp cp)
  have ep := zero_le_one.trans eOne
  have uOne : 1≤U := le_add_of_nonneg_right (mul_nonneg ep (zero_le_one.trans dOne))
  have pOne : 1≤P := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le cOne ((Real.one_le_exp_iff).mpr ep)) (one_le_pow₀ uOne)
  refine ⟨P,pOne,?_⟩
  intro δ I B hi degree dTwo bTwo small
  let a := 1/(δ:ℝ)
  let L := 1+Real.log B
  let T := B*Real.exp (E*δ)
  let S := {x : Vec K N | x∈integralBox K N B ∧ Fin.snoc x 1∈zeroLocus K I}
  have δOne : (1:ℝ)≤δ := by exact_mod_cast (show 1≤δ by omega)
  have δpos := zero_lt_one.trans_le δOne
  have bp : 0<B := by linarith
  have bOne : 1≤B := by linarith
  have lp : 1≤L := le_add_of_nonneg_right (Real.log_nonneg bOne)
  have power := Real.one_le_rpow bOne (show 0≤a by dsimp [a]; positivity)
  have compare : L≤Real.log (3*B) := by
    rw [Real.log_mul (by norm_num : (3:ℝ)≠0) bp.ne']
    exact add_le_add ((Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le) le_rfl
  have chart := curveIntegralChart_cardLe I hi bOne
  refine ⟨chart.1,?_⟩
  change (S.ncard:ℝ)≤_
  by_cases geom : primeGeometric I
  swap
  · obtain ⟨finite,cap⟩ := nongeometricCurve_projectiveCount I hi degree geom
    have card := chart.2.trans ((Set.ncard_le_ncard
      (show atHeight (idealPoints I) B⊆idealPoints I from fun _ h ↦ h.1) finite).trans cap)
    have plus := le_mul_of_one_le_left (sq_nonneg (δ:ℝ)) pOne
    exact (show (S.ncard:ℝ)≤(δ:ℝ)^2 by exact_mod_cast card).trans
      ((plus.trans (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans pOne) (sq_nonneg _)) power)).trans
        (le_mul_of_one_le_right (by positivity [zero_le_one.trans pOne]) (one_le_pow₀ (lp.trans compare))))
  by_cases proper : X (Fin.last N)∈I
  · have empty : S=∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      one_ne_zero (by simpa only [aeval_X,Fin.snoc_last] using hx.2 _ proper)
    rw [empty,Set.ncard_empty,Nat.cast_zero]
    positivity [zero_le_one.trans pOne,zero_le_one.trans (lp.trans compare)]
  have logEq : 1+Real.log T=L+E*δ := by
    rw [show T=B*Real.exp (E*δ) from rfl,Real.log_mul bp.ne' (Real.exp_pos _).ne',Real.log_exp]
    dsimp [L]; ring
  have big : 2≤T := bTwo.trans (le_mul_of_one_le_right bp.le ((Real.one_le_exp_iff).mpr (mul_nonneg ep δpos.le)))
  have cutoff : (δ:ℝ)≤3*(1+Real.log T) := by
    rw [logEq]
    linarith only [lp,le_mul_of_one_le_left δpos.le eOne,δpos]
  have lbound : 1+Real.log T≤U*Real.log (3*B) := by
    rw [logEq]
    exact (show L+E*δ≤U*L by dsimp [U]; linarith only [mul_le_mul_of_nonneg_left small ep]).trans
      (mul_le_mul_of_nonneg_left compare (zero_le_one.trans uOne))
  have powT : T^a=B^a*Real.exp E := by
    rw [show T=B*Real.exp (E*δ) from rfl,Real.mul_rpow bp.le (Real.exp_pos _).le,←Real.exp_mul]
    congr 2
    dsimp only [a]; field_simp
  obtain ⟨A,F,entries,first,kernel,hF,_,_⟩ := boundedAffineCurveProjection I hi geom degree (by omega) (Fin.last N) proper
  have scale : (c*δ)^d≤Real.exp (E*δ) := calc
    _ ≤ (Real.exp (c*δ))^d := pow_le_pow_left₀ (mul_nonneg cp δpos.le)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) d
    _ = Real.exp ((d:ℝ)*(c*δ)) := (Real.exp_natCast_mul ..).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [E]; linarith only [δpos])
  have width (x) (box : x∈integralBox K N B) (i : Fin 2) : integralWidth (intMap A (Fin.snoc x 1) i.succ) T := by
    have h := affineProjection_boxWidth A entries bOne x box i.succ
    exact ⟨h.1,fun v ↦ (h.2 v).trans ((mul_le_mul_of_nonneg_right scale bp.le).trans_eq (mul_comm ..))⟩
  obtain ⟨r,cuts,rpos,cost,forms,covers⟩ := cover F T hF.1 hF.irreducible dTwo big cutoff
  have points := affineProjectedCurve_coverCount I hi degree A F first kernel bOne width cuts rpos forms covers
  have num : (S.ncard:ℝ)≤((cuts.card:ℝ)*r)*δ := by exact_mod_cast points.trans_eq (Nat.mul_assoc ..).symm
  change (cuts.card:ℝ)*r≤C*δ*T^a*(1+Real.log T)^9 at cost
  rw [powT] at cost
  have logp := Real.log_nonneg (show 1≤T by linarith)
  have total := cost.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith only [logp] : 0≤1+Real.log T) lbound 9)
    (by positivity [zero_le_one.trans cOne,Real.rpow_nonneg bp.le a]))
  exact num.trans ((mul_le_mul_of_nonneg_right total δpos.le).trans_eq (by dsimp only [P,a]; ring))

/-- All integral curves of degree at least two, including curves which
split over the algebraic closure. The constant is independent of δ. -/
theorem uniformAffineCurve_count (K : Type) [Field K] [NumberField K] (N : ℕ) :
    ∃ C≥(1:ℝ), ∀ {δ : ℕ} (I : Ideal (Poly K (N+1))) (B : ℝ), IsProjectiveIdeal I →
      DimDegree I 1 δ → 2≤δ → 2≤B →
      CardBound {x : Vec K N | x∈integralBox K N B ∧ Fin.snoc x 1∈zeroLocus K I}
        (C*δ^2*B^(1/(δ:ℝ))*(Real.log (3*B))^12) := by
  obtain ⟨D,dOne,H,hOne,high⟩ := variableDegreeAffine_highDegreeCount K N
  obtain ⟨L,lOne,low⟩ := variableDegreeAffine_lowDegreeCount K N D dOne
  let C := max H L
  have hc : H≤C := le_max_left ..
  have lc : L≤C := le_max_right ..
  have cp := zero_le_one.trans (hOne.trans hc)
  refine ⟨C,hOne.trans hc,?_⟩
  intro δ I B hi degree dTwo bTwo
  have bo : 1≤B := by linarith
  have logOne : 1≤Real.log (3*B) := (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans (le_mul_of_one_le_right (by norm_num) bo))
  have grow := Real.one_le_rpow bo (show 0≤1/(δ:ℝ) by positivity)
  by_cases large : D*(1+Real.log B)<δ
  · apply (high I B hi degree bTwo large).weaken
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans
      (le_mul_of_one_le_right (mul_nonneg cp (sq_nonneg _)) grow)) (pow_nonneg (zero_le_one.trans logOne) _)
  apply (low I B hi degree dTwo bTwo (le_of_not_gt large)).weaken
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lc (sq_nonneg _)) (zero_le_one.trans grow))
    (pow_le_pow_right₀ logOne (by decide : 9≤12)) (pow_nonneg (zero_le_one.trans logOne) _)
    (mul_nonneg (mul_nonneg cp (sq_nonneg _)) (zero_le_one.trans grow))

end DimensionGrowth
