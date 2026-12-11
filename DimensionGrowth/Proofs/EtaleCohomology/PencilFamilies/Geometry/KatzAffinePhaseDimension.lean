/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonHomogenization
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointDiagonal

/-! The high-singularity part of the affine exponential-sum clause of KATZ.
Its exponent follows from the dimension estimate on the affine intersection. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Katz

/-- Uniform in the finite field and the coefficients of the two polynomials.
Only the fixed leading forms enter in this range. -/
theorem affinePhase_bound_of_large_singularDimension (n : ℕ) (width : 2 ≤ n) :
    ∃ C ≥ (0 : ℝ), ∀ (k : Type) [Field k] [Fintype k] (q f : Poly k n) (v : Vec k n)
      (ψ : AddChar k ℂ) (a : ℤ), q.totalDegree ≤ 3 → f.totalDegree ≤ 3 → (n : ℤ)-3 ≤ a →
      affineDim {x | eval x (atInfinity f) = 0 ∧ eval x (atInfinity q) = 0} ≤ ↑(n-2) →
      ‖phaseSum ψ {x | eval x q = 0 ∧ eval x f = 0} (dot v)‖ ≤
        C * residueSize k^(((n:ℝ)-1+a)/2) := by
  obtain ⟨C,hC,count⟩ := Marmon.equationCount n 2 3
  refine ⟨C,hC,?_⟩
  intro k _ _ q f v ψ a dq df high dim
  let fs := ![q,f]
  have geom : dimAtMost (Marmon.locus (Marmon.leadingForms (fun i ↦ geometric (fs i)))) (n-2 : ℕ) := by
    rw [← Marmon.leadingForms_map]
    apply dimAtMost_of_affineDim_le
    simpa [fs,Marmon.locus,Fin.forall_fin_two,and_comm] using dim
  have bound := count k fs (n-2) (fun i ↦ by fin_cases i <;> first | exact dq | exact df)
    (Marmon.affine_dimension _ geom)
  have eq : Marmon.locus fs = {x | eval x q = 0 ∧ eval x f = 0} := by ext x; simp [Marmon.locus,fs,Fin.forall_fin_two]
  rw [eq] at bound
  apply (endpointPhaseSum_le_card ψ _ _).trans (bound.trans ?_)
  apply mul_le_mul_of_nonneg_left _ hC
  rw [← Real.rpow_natCast,Nat.cast_sub width]
  apply Real.rpow_le_rpow_of_exponent_le
  · change (1 : ℝ) ≤ (Fintype.card k : ℝ)
    exact_mod_cast (show 1 ≤ Fintype.card k from Fintype.card_pos)
  · have h : (n : ℝ)-3 ≤ a := by exact_mod_cast high
    push_cast
    linarith

/-- The remaining cancellation range in the finite-field exponential sum.
The dimension n and its two allowed values are supplied by the KATZ node. -/
@[expose] def AffinePhaseCancellation (n : ℕ) (C : ℝ) (p₀ : ℕ) (a : ℤ) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (q f : Poly k n) (v : Vec k n) (ψ : AddChar k ℂ),
    q.totalDegree = 2 → f.totalDegree = 3 → ψ ≠ 1 → v ≠ 0 →
    let F := atInfinity f
    let Q := atInfinity q
    let L := geometric (linForm v)
    affineDim (homogeneousSection Q F L) = ↑(n-3) →
    affineDim {x | eval x F = 0 ∧ eval x Q = 0} = ↑(n-2) →
    dimAtMost (singularCI ![Q,F,L]) (a+1) →
    ‖phaseSum ψ {x | eval x q = 0 ∧ eval x f = 0} (dot v)‖ ≤ C*residueSize k^(((n:ℝ)-1+a)/2)

/-- Only the finitely many integral dimensions from -1 through n-4 require
cancellation. The choice of constants can be made separately for each of them. -/
theorem affinePhase_allDimensions_of_cancellation (n : ℕ) (width : 2 ≤ n)
    (low : ∀ a : ℤ, -1 ≤ a → a < (n : ℤ)-3 → ∃ C p₀, AffinePhaseCancellation n C p₀ a) :
    ∃ (C : ℝ) (p₀ : ℕ), ∀ a : ℤ, -1 ≤ a → AffinePhaseCancellation n C p₀ a := by
  classical
  let S := Finset.Ico (-1 : ℤ) ((n:ℤ)-3)
  have chooseLow (a : S) : ∃ C p₀, AffinePhaseCancellation n C p₀ a.val :=
    low _ (Finset.mem_Ico.mp a.property).1 (Finset.mem_Ico.mp a.property).2
  choose C p₀ valid using chooseLow
  obtain ⟨B,hB,coarse⟩ := affinePhase_bound_of_large_singularDimension n width
  let D := Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Option S)).Nonempty) (Option.elim' B C)
  let p := Finset.univ.sup p₀
  refine ⟨D,p,?_⟩
  intro a ha k _ _ large q f v ψ dq df nt nv F Q L cut pair singular
  have pow₀ : 0 ≤ residueSize k^(((n:ℝ)-1+a)/2) := Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card k)) _
  by_cases h : a < (n:ℤ)-3
  · let b : S := ⟨a,Finset.mem_Ico.mpr ⟨ha,h⟩⟩
    have part := valid b k ((Finset.le_sup (f := p₀) (Finset.mem_univ b)).trans_lt large) q f v ψ dq df nt nv cut pair singular
    exact part.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' (Option.elim' B C) (Finset.mem_univ (some b))) pow₀)
  · have part := coarse k q f v ψ a (dq.trans_le (by decide)) df.le (not_lt.mp h) pair.le
    exact part.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' (Option.elim' B C) (Finset.mem_univ none)) pow₀)

end DimensionGrowth.Katz
