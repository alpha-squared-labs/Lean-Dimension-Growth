/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeLogSurfaces
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.BCKHypersurfaceReduction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! All fixed degrees and the large-degree interpolation range can be
removed from the remaining statement of BCK, Theorem 4. The remaining
constant must be uniform as the intermediate degree varies. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Only geometrically integral hypersurfaces in the variable-degree
interval occur here. The lower endpoint D may be chosen in advance. -/
def BCKIntermediateDegreeBounds (K : Type) [Field K] [NumberField K] (n D : ℕ) (C : ℝ) (κ : ℕ) : Prop :=
  ∀ {δ : ℕ} (F : Poly K (n+2)) (B : ℝ), geoForm δ F → 2≤B → 4≤δ → D<δ →
    (δ:ℝ)≤4*((n:ℝ)+1)*(n+2)*(1+Real.log B)^n →
    CardBound (atHeight (hypersurface F) B) (C*δ^2*B^n*(Real.log (3*B))^κ)

/-- Given any fixed cutoff D ≥ 3, the complete published counting
node reduces to the remaining intermediate degrees strictly above D.
All cubic, curve, geometrically reducible and finite-degree ranges
are supplied internally. -/
theorem publishedCounting_of_intermediateDegrees (D : ℕ) (cutoff : 3≤D)
    (remaining : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 2≤n →
      ∃ C κ, 0<C ∧ BCKIntermediateDegreeBounds K n D C κ) : Claim.publishedCounting := by
  apply publishedCounting_of_smallDegreeGeometricHypersurfaces
  intro K _ _ n two
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  obtain ⟨S,μ,sp,mid⟩ := remaining K (s+1) two
  obtain ⟨κ,bound⟩ := fixedDegreeHypersurface_logCount K
  choose C pos exactDegree using fun j : Fin (D+1) ↦ bound s (max 3 j.val) (le_max_left ..)
  have arity : s+1+2=3+s := by omega
  rw [←arity] at exactDegree
  let U := ∑ j, C j
  let E := max S U
  let v := max κ μ
  have ep : 0<E := sp.trans_le (le_max_left ..)
  have cLe (j) : C j≤E := (Finset.single_le_sum (fun i _ ↦ (pos i).le) (Finset.mem_univ j)).trans
    (le_max_right ..)
  refine ⟨E,v,ep,?_⟩
  intro δ F B geo big
  let L := Real.log (3*B)
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have lo : 1≤L := (by linarith [Real.log_three_gt_d9] : (1:ℝ)≤Real.log 3).trans
    (Real.log_le_log (by norm_num) (by linarith))
  have pad {c x : ℝ} {e : ℕ} (cap : c≤E) (xp : 0≤x) (ex : e≤v) :
      c*x*L^e≤E*x*L^v :=
    mul_le_mul (mul_le_mul_of_nonneg_right cap xp) (pow_le_pow_right₀ lo ex) (pow_nonneg (zero_le_one.trans lo) _)
      (mul_nonneg ep.le xp)
  have bounded (small : δ≤D) (three : 3≤δ) : CardBound (atHeight (hypersurface F) B)
      (E*B^((s:ℝ)+max 1 (2/Real.sqrt (δ:ℝ)))*L^v) := by
    let j : Fin (D+1) := ⟨δ,Nat.lt_succ_of_le small⟩
    have h := exactDegree j
    rw [show max 3 j.val=δ from max_eq_right three] at h
    exact (h F geo B big).weaken (pad (cLe j) (Real.rpow_nonneg bp.le _) (le_max_left ..))
  constructor
  · intro four threshold
    by_cases small : δ≤D
    · have rootLe : (2:ℝ)≤Real.sqrt (δ:ℝ) := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
        (by exact_mod_cast (show 2^2≤δ from four))
      have degreeFactor : 2/Real.sqrt (δ:ℝ)≤1 := (div_le_one (by linarith : 0<Real.sqrt (δ:ℝ))).mpr rootLe
      have ex : B^((s:ℝ)+max 1 (2/Real.sqrt (δ:ℝ)))=B^(s+1) := by
        rw [max_eq_left degreeFactor,←Nat.cast_add_one,Real.rpow_natCast]
      have h := bounded small (by omega)
      rw [ex] at h
      exact h.weaken (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right ep.le (one_le_pow₀ (by exact_mod_cast (show 1≤δ by omega) : (1:ℝ)≤δ)))
        (pow_nonneg bp.le _)) (pow_nonneg (zero_le_one.trans lo) _))
    have h := mid F B geo big four (lt_of_not_ge small) threshold
    apply h.weaken
    simpa only [mul_assoc,L] using (pad (x:=(δ:ℝ)^2*B^(s+1)) (le_max_left ..)
      (mul_nonneg (sq_nonneg _) (pow_nonneg bp.le _)) (le_max_right ..))
  · rintro _ rfl
    have root := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)
    have twoRoot : 1≤2/Real.sqrt 3 := (le_div_iff₀ root).mpr (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)])
    have h := bounded cutoff le_rfl
    simpa only [Nat.cast_ofNat,max_eq_right twoRoot,Nat.cast_succ,add_sub_cancel_right,L] using h

end DimensionGrowth
