/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Lattices
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! The short-section count covers the points missed by the flags and those lying on proper
integral sections. The points left for the Fano count must lie on a short contained three-space at
the very same cutoff. -/

public noncomputable section
namespace DimensionGrowth

theorem shortFlags_outsideContained (flags : Claim.shortFlags)
    (K : Type) [Field K] [NumberField K] {n : ℕ} (hn : n = 7 ∨ n = 8) {η : ℝ} (hη : 0 < η)
    (five : n = 8 → ∀ (N : ℕ) (ε : ℝ), 0 < ε → varietyEstimate K N 3 (fun d ↦ d = 5) ε) :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ (F : Poly K n) (B : ℝ),
      geoForm 3 F → ¬singularCodim F 1 → 6 ≤ effective F → 2 ≤ B →
      CardBound {P ∈ atHeight (hypersurface F) B | ¬shortContainedSpace F P.rep
        (A*B^(((n:ℝ)-4)/(n-1)))} (C*B^((n:ℝ)-2+η)) := by
  obtain ⟨A, C, hA, hC, count⟩ := flags.1 K n η hn hη five
  refine ⟨A, 2*C, hA, by positivity, ?_⟩
  intro F B geo normal rank hB
  obtain ⟨missed, proper⟩ := count F B geo normal rank hB
  apply (missed.union proper).subset _ |>.weaken
  · ring_nf
    exact le_rfl
  · rintro P ⟨hx, hP⟩
    by_cases hit : shortIntegralSection F P.rep (A*B^(((n:ℝ)-4)/(n-1)))
    · exact Or.inr ⟨hx, hit⟩
    · exact Or.inl ⟨hx, fun h ↦ h.elim hP hit⟩

/-- The strict bounds for the square of the covering degree and the
two other nonlinear component costs, including n=9 in the sevenfold count with large Gauss image. -/
theorem shortSection_exponents {n : ℕ} (hn : n = 7 ∨ n = 8 ∨ n = 9) :
    let q := ((n:ℝ)-4)/(n-1)
    let t := Real.sqrt 3
    t + q*((n:ℝ)-1/t) < n-2 ∧
    q*n + (1-q/4)*max (1+5*t/16) (2/3+t/2) < n-2 ∧
    q*n < n-2 ∧ 2+q*(n-1) = n-2 := by
  have pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have square := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have upper : Real.sqrt 3 < 26/15 := by nlinarith
  rcases hn with rfl | rfl | rfl <;>
    norm_num <;>
    constructor
  all_goals first
    | (field_simp [pos.ne']; nlinarith)
    | (rcases le_total (1+5*Real.sqrt 3/16) (2/3+Real.sqrt 3/2) with h | h <;>
       simp only [max_eq_right h, max_eq_left h] <;> linarith)

end DimensionGrowth
