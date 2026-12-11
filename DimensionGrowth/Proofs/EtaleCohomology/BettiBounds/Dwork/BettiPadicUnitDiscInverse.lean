/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-! Inversion of an integral power series X + O(X²) on the open unit
disc of a complete ultrametric field. The inverse preserves the norm. -/
@[expose] public noncomputable section
open Finset Filter IsUltrametricDist
open scoped Topology NNReal Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

omit [CompleteSpace K] in
private theorem sumBound {f : ℕ → K} (h : Summable f) (C : ℝ) (pos : 0≤C) (b : ∀ n,‖f n‖≤C) :
    ‖∑' n,f n‖≤C :=
  le_of_tendsto h.hasSum.norm (Eventually.of_forall (fun _ ↦ norm_sum_le_of_forall_le_of_nonneg pos (fun i _ ↦ b i)))

omit [CompleteSpace K] in
private theorem differencePow (ρ : ℝ) {x y : K} (hx : ‖x‖≤ρ) (hy : ‖y‖≤ρ) (n : ℕ) :
    ‖x^(n+1)-y^(n+1)‖≤ρ^n*‖x-y‖ := by
  have positive := (norm_nonneg _).trans hx
  rw [←geom_sum₂_mul,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply norm_sum_le_of_forall_le_of_nonneg (pow_nonneg ((norm_nonneg _).trans hx) _)
  intro i hi
  have le : i≤n := by simpa using hi
  rw [norm_mul,norm_pow,norm_pow,show n+1-1-i=n-i by omega]
  calc
    _ ≤ ρ^i*ρ^(n-i) := by gcongr
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le le]

private def tailSeries (a : ℕ → K) (x : K) := ∑' n : ℕ,a n*x^(n+2)

omit [IsUltrametricDist K] in
private theorem tailSummable (a : ℕ → K) (bound : ∀ n,‖a n‖≤1) (x : K) (hx : ‖x‖<1) :
    Summable (fun n : ℕ ↦ a n*x^(n+2)) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hx) (fun n ↦ ?_)
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (bound n)).trans (pow_le_pow_of_le_one (norm_nonneg _) hx.le (by omega))

private theorem tailNorm (a : ℕ → K) (bound : ∀ n,‖a n‖≤1) {x : K} {ρ : ℝ} (hx : ‖x‖≤ρ) (small : ρ<1) :
    ‖tailSeries a x‖≤ρ^2 := by
  apply sumBound (tailSummable a bound x (hx.trans_lt small)) _ (sq_nonneg _) (fun n ↦ ?_)
  rw [norm_mul,norm_pow]
  exact ((mul_le_of_le_one_left (by positivity) (bound n)).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)).trans
    (pow_le_pow_of_le_one ((norm_nonneg _).trans hx) small.le (by omega))

private theorem tailLipschitz (a : ℕ → K) (bound : ∀ n,‖a n‖≤1) {x y : K} {ρ : ℝ}
    (hx : ‖x‖≤ρ) (hy : ‖y‖≤ρ) (small : ρ<1) : ‖tailSeries a x-tailSeries a y‖≤ρ*‖x-y‖ := by
  have sx := tailSummable a bound x (hx.trans_lt small)
  have sy := tailSummable a bound y (hy.trans_lt small)
  have nonneg := (norm_nonneg _).trans hx
  unfold tailSeries
  rw [←sx.tsum_sub sy]
  apply sumBound (sx.sub sy) _ (mul_nonneg nonneg (norm_nonneg _))
  intro n
  rw [←mul_sub,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (bound n)).trans
  apply (differencePow ρ hx hy (n+1)).trans
  exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_of_le_one nonneg small.le (show 1≤n+1 by omega))
    (norm_nonneg _)

theorem integralSeries_tail_bound (a : ℕ → K) (bound : ∀ n,‖a n‖≤1) (x : K) (small : ‖x‖<1) :
    ‖∑' n : ℕ,a n*x^(n+2)‖≤‖x‖^2 := tailNorm a bound le_rfl small

/-- For each target of norm strictly between zero and one, the series
x + sum a_n x^(n+2) takes that value at a point of exactly the same norm. -/
theorem exists_integralSeries_inverse (a : ℕ → K) (bound : ∀ n,‖a n‖≤1) (t : K)
    (pos : 0<‖t‖) (small : ‖t‖<1) :
    ∃ x : K,‖x‖=‖t‖ ∧ x+∑' n : ℕ,a n*x^(n+2)=t := by
  let B := Metric.closedBall (0:K) ‖t‖
  let : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have val (x : B) : ‖(x:K)‖≤‖t‖ := by simpa only [B,Metric.mem_closedBall,dist_eq_norm,sub_zero] using x.property
  have loss : ‖t‖^2<‖t‖ := by nlinarith
  let f (x : B) : B := ⟨t-tailSeries a x,by
    simp only [B,Metric.mem_closedBall,dist_eq_norm,sub_zero]
    rw [sub_eq_add_neg]
    exact (norm_add_le_max ..).trans (max_le le_rfl (by rw [norm_neg]; exact (tailNorm a bound (val x) small).trans loss.le))⟩
  let c : ℝ≥0 := ⟨‖t‖,pos.le⟩
  have con : ContractingWith c f := by
    refine ⟨small,LipschitzWith.of_dist_le_mul (fun x y ↦ ?_)⟩
    change dist (t-tailSeries a x) (t-tailSeries a y)≤‖t‖*dist (x:K) (y:K)
    rw [dist_eq_norm,dist_eq_norm]
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
    exact tailLipschitz a bound (val x) (val y) small
  let : Nonempty B := ⟨⟨t,by simp [B,Metric.mem_closedBall,dist_eq_norm]⟩⟩
  let x := con.fixedPoint f
  have fixed := congrArg Subtype.val con.fixedPoint_isFixedPt.eq
  change t-tailSeries a x=(x:K) at fixed
  have eq : (x:K)+tailSeries a x=t := (eq_add_of_sub_eq fixed).symm
  refine ⟨x,le_antisymm (val x) ?_,eq⟩
  have upper := norm_add_le_max (x:K) (tailSeries a x)
  rw [eq] at upper
  exact (le_max_iff.mp upper).resolve_right (not_le.mpr ((tailNorm a bound (val x) small).trans_lt loss))

end DimensionGrowth.BettiPhaseGraph
