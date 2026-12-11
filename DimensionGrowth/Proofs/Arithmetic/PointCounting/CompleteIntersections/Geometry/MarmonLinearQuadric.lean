/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonLinearElimination
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonLowDegreeCount

/-! The original Marmon estimate for an arbitrary number of affine linear
equations and at most one quadratic. All constants precede the finite field
and the coefficients. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.Marmon

/-- A multidegree admitting at most one quadratic and otherwise linear
equations. The empty subfamily is allowed. -/
def atMostOneQuadric {r : ℕ} (ds : Fin r → ℕ) : Prop :=
  (∀ i, ds i ≤ 2) ∧ ∀ i j, 1 < ds i → 1 < ds j → i = j

/-- The projective estimate for the given multidegree, in every odd
characteristic and for any dimension bound on the singular cone. -/
theorem projectiveLinearQuadric_count {k : Type} [Field k] [Fintype k] (odd : ringChar k ≠ 2)
    {n r : ℕ} (room : r < n) (fs : Fin r → Poly k n) (ds : Fin r → ℕ) (profile : atMostOneQuadric ds)
    (pos : ∀ i, 0 < ds i) (hom : ∀ i, (fs i).IsHomogeneous (ds i))
    (dim : affineDim (locus (fun i ↦ geometric (fs i))) = ↑(n-r))
    (t : ℕ) (sing : dimAtMost (singularCI (fun i ↦ geometric (fs i))) t) :
    |((projectiveLocus fs).ncard : ℝ) - ∑ j ∈ Finset.range (n-r), residueSize k^j| ≤
      2 * residueSize k^(((n : ℝ)-r-1+t)/2) := by
  obtain ⟨m,l,e,gs,_,_,fit,d,deg,N,D,S⟩ := reduceToNonlinear n r room fs ds pos hom dim
  have allEq (i j : Fin l) : i = j := e.injective (profile.2 _ _ (deg i).1 (deg j).1)
  have size : l ≤ 1 := by
    have ss : Subsingleton (Fin l) := ⟨allEq⟩
    simpa using Fintype.card_le_one_iff_subsingleton.mpr ss
  rw [← N, ← d]
  cases l with
  | zero =>
    have count := projectiveLinear_count gs (fun i ↦ Fin.elim0 i) (m-0) D
    have val : ((projectiveLocus gs).ncard : ℝ) = ∑ j ∈ Finset.range (m-0), residueSize k^j := by
      unfold residueSize
      exact_mod_cast count
    rw [val, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  | succ l =>
    obtain rfl : l = 0 := by omega
    have two (i : Fin 1) : ds (e i) = 2 := le_antisymm (profile.1 _) (deg i).1
    have nz := equation_ne_zero_of_expected fit.le gs (fun j ↦ ds (e j)) (fun j ↦ pos _) (fun j ↦ (deg j).2) D 0
    have count := projectiveQuadric_count (by omega : 0 < m) odd gs (fun i ↦ two i ▸ (deg i).2) nz t (S t sing)
    have h : (m : ℝ)-1 = n-(r : ℝ) := by
      have := congrArg (fun i : ℕ ↦ (i : ℝ)) d
      simpa only [Nat.cast_sub fit.le, Nat.cast_sub room.le, Nat.cast_one, Nat.zero_add] using this
    rwa [show (m : ℝ)-2+t = n-(r : ℝ)-1+t by linarith] at count

/-- The affine estimate over every odd finite field. Both projective
counts reduce over that same field to a linear space or a single quadric. -/
theorem affineCompleteIntersection_linearQuadric_odd (n r b : ℕ) (room : r < n) :
    ∃ C : ℝ, ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ (fs : Fin r → Poly k n) (s : ℤ), atMostOneQuadric (fun i ↦ (fs i).totalDegree) →
      (∀ i, 1 ≤ (fs i).totalDegree ∧ (fs i).totalDegree ≤ b) →
      affineDim (locus (fun i ↦ atInfinity (fs i))) = ↑(n-r) →
      dimAtMost (singularCI (fun i ↦ atInfinity (fs i))) (s+1) → -1 ≤ s →
      |((locus fs).ncard : ℝ) - residueSize k^(n-r)| ≤ C*residueSize k^(((n:ℝ)-r+2+s)/2) := by
  obtain ⟨C,est⟩ := affineEstimate_of_projectiveDegrees (fields := fun _ p ↦ p ≠ 2)
    (dimensions := fun _ ↦ True) atMostOneQuadric
    (fun _ _ _ fit ↦ ⟨2, by norm_num, fun _ _ _ odd fs ds profile deg dim t _ sing ↦
      projectiveLinearQuadric_count odd fit fs ds profile (fun i ↦ (deg i).1) (fun i ↦ (deg i).2.2) dim t sing⟩)
    n r b room
  exact ⟨C,fun k _ _ odd fs s profile deg dim sing hs ↦ est k odd fs s profile deg dim sing hs trivial⟩

/-- At the prime two the whole affine space has at most 2^n points.
Together with the odd-field estimate this gives the original MARMON
range for the specified multidegree in every prime field. -/
theorem affineCompleteIntersection_linearQuadric (n r b : ℕ) (room : r < n) :
    ∃ C : ℝ, ∀ (k : Type) [Field k] [Fintype k], Fintype.card k = ringChar k →
      ∀ (fs : Fin r → Poly k n) (s : ℤ), atMostOneQuadric (fun i ↦ (fs i).totalDegree) →
      (∀ i, 1 ≤ (fs i).totalDegree ∧ (fs i).totalDegree ≤ b) →
      affineDim (locus (fun i ↦ atInfinity (fs i))) = ↑(n-r) →
      dimAtMost (singularCI (fun i ↦ atInfinity (fs i))) (s+1) → -1 ≤ s →
      |((locus fs).ncard : ℝ) - residueSize k^(n-r)| ≤ C*residueSize k^(((n:ℝ)-r+2+s)/2) := by
  obtain ⟨C,est⟩ := affineCompleteIntersection_linearQuadric_odd n r b room
  refine ⟨max C ((2 : ℝ)^n), ?_⟩
  intro k _ _ prime fs s profile deg dim sing hs
  by_cases two : ringChar k = 2
  · have q : residueSize k = 2 := by change (Fintype.card k : ℝ) = 2; exact_mod_cast prime.trans two
    rw [q]
    have size : (locus fs).ncard ≤ Fintype.card k ^ n := by
      simpa [Nat.card_eq_fintype_card] using Set.ncard_le_ncard (Set.subset_univ (locus fs))
    rw [prime.trans two] at size
    have cap : ((locus fs).ncard : ℝ) ≤ 2^n := by exact_mod_cast size
    have main := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le n r)
    have bounded : |((locus fs).ncard : ℝ) - 2^(n-r)| ≤ 2^n := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (locus fs).ncard, show (0:ℝ) ≤ 2^(n-r) by positivity]
    have scale : (1 : ℝ) ≤ 2^(((n:ℝ)-r+2+s)/2) := Real.one_le_rpow (by norm_num) (by
      have h : (r : ℝ) ≤ n := by exact_mod_cast room.le
      have h' : (-1 : ℝ) ≤ s := by exact_mod_cast hs
      linarith)
    exact bounded.trans ((le_max_right ..).trans (le_mul_of_one_le_right ((by positivity : (0:ℝ) ≤ 2^n).trans
      (le_max_right ..)) scale))
  · exact (est k two fs s profile deg dim sing hs).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end DimensionGrowth.Marmon
