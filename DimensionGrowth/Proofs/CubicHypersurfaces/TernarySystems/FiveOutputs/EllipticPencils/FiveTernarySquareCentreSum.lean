/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryExceptionalPhase
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.ScalarSums
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree

/-! An elementary bound on the two-dimensional square-centre chart
when the residual cubic vanishes. The substitution s = uy converts
the phase to a linear function of y with quadratic slope in u. -/

public noncomputable section
open Polynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

private theorem squareCentre_raySum (ψ : AddChar k ℂ) (nt : ψ≠1) (A D E c : k)
    (active : A≠0 ∨ D≠0 ∨ E≠0) :
    ‖∑ y : k, ∑ u : k, ψ (y*(A*u^2+D*u+E)+(A*u+c))‖ ≤ 2*(Fintype.card k:ℝ) := by
  let P : Polynomial k := C A*X^2+C D*X+C E
  have ne : P≠0 := by
    intro zero
    have coeff (i : ℕ) := congrArg (fun Q : Polynomial k ↦ Q.coeff i) zero
    rcases active with h|h|h
    · exact h (by simpa [P,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using coeff 2)
    · exact h (by simpa [P,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using coeff 1)
    · exact h (by simpa [P,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using coeff 0)
  let R := Finset.univ.filter (fun u : k ↦ A*u^2+D*u+E=0)
  have small : R.card≤2 := by
    apply (card_le_degree_of_subset_roots (p:=P) (Z:=R) (fun u hu ↦ (mem_roots ne).2 ?_)).trans
    · dsimp [P]; compute_degree
    · simpa [P,IsRoot] using (Finset.mem_filter.mp hu).2
  have sum (u : k) : (∑ y : k, ψ (y*(A*u^2+D*u+E)+(A*u+c)))=
      (if u∈R then (Fintype.card k:ℂ) else 0)*ψ (A*u+c) := by
    simp only [AddChar.map_add_eq_mul,←Finset.sum_mul,mul_comm _ (A*u^2+D*u+E),sum_char_mul ψ nt]
    simp [R]
  rw [Finset.sum_comm]
  simp_rw [sum]
  apply (norm_sum_le ..).trans
  calc
    _ = ∑ u : k, (if u∈R then (Fintype.card k:ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro u _
          split_ifs <;> simp [AddChar.norm_apply]
    _ = (R.card:ℝ)*Fintype.card k := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast small) (Nat.cast_nonneg _)

private theorem squareCentre_openDifference [NeZero (2:k)] (ψ : AddChar k ℂ) (μ δ y : k)
    (unit : δ≠0) (hy : y≠0) (g : k → k) :
    ‖(∑ s : k, if squareCentreChartOpen μ δ s y then ψ (g s) else 0)-∑ s : k,ψ (g s)‖ ≤ 5 := by
  let z := μ*y/δ
  let V : Finset k := {0,-1,z-1,z,(z-1)/2}
  have kept (s : k) (out : s∉V) : squareCentreChartOpen μ δ s y := by
    have slope : z*δ=μ*y := div_mul_cancel₀ _ unit
    have cut (x : k) (h : μ*y=x*δ) : z=x := mul_right_cancel₀ unit (slope.trans h)
    have off : s≠0 ∧ s≠ -1 ∧ s≠z-1 ∧ s≠z ∧ s≠(z-1)/2 := by simpa [V] using out
    refine ⟨off.1,fun h ↦ off.2.1 (eq_neg_of_add_eq_zero_left h),hy,?_,?_,?_⟩
    · intro bad
      exact off.2.2.1 (by linear_combination -(cut (s+1) (sub_eq_zero.mp bad)))
    · intro bad
      exact off.2.2.2.1 (cut s (by linear_combination -bad)).symm
    · intro bad
      exact off.2.2.2.2 ((eq_div_iff (NeZero.ne (2:k))).mpr (by linear_combination -(cut (2*s+1) (sub_eq_zero.mp bad))))
  rw [←Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ s : k, if s∈V then (1:ℝ) else 0 := Finset.sum_le_sum fun s _ ↦ by
      by_cases on : s∈V
      · split_ifs <;> simp_all [AddChar.norm_apply]
      · simp [on,kept s on]
    _ = (V.card:ℝ) := by simp
    _ ≤ 5 := by
      have cap : V.card ≤ 5 := Finset.card_le_five
      exact Nat.cast_le.mpr cap

/-- On the actual open with its scalar exclusions, every nonconstant
frequency gives an O(q) sum without a cohomological input. The constant
frequencies impose the three independent equations M = D = E = 0. -/
theorem fiveTernary_squareCentre_zeroResidual_sum [NeZero (2:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (a μ δ M D E : k) (unit : δ≠0) (active : M≠0 ∨ D≠0 ∨ E≠0) :
    ‖∑ y : k, ∑ s : k, if squareCentreChartOpen μ δ s y then ψ (squareCentrePhase a μ δ 0 M D E s y) else 0‖
      ≤ 8*residueSize k := by
  let q : ℝ := Fintype.card k
  let A := δ*M
  let g (s y : k) := squareCentrePhase a μ δ 0 M D E s y
  let L (y : k) := ∑ u : k, ψ (y*(A*u^2+D*u+E)+(A*u+ -(μ*M)))
  let S (y : k) := ∑ s : k, if squareCentreChartOpen μ δ s y then ψ (g s y) else 0
  have ray := squareCentre_raySum ψ nt A D E (-(μ*M)) (active.imp (mul_ne_zero unit) id)
  have diff (y : k) : ‖S y-L y‖ ≤ (if y=0 then q else 5) := by
    by_cases zero : y=0
    · subst y
      have empty : S 0=0 := by simp [S,squareCentreChartOpen]
      rw [empty,zero_sub,norm_neg,ite_eq_left rfl]
      exact (norm_sum_le ..).trans (by simp [q,AddChar.norm_apply])
    · rw [ite_eq_right zero]
      have sum : (∑ s : k,ψ (g s y))=L y := by
        rw [←Equiv.sum_comp (Equiv.mulLeft₀ y zero)]
        apply Finset.sum_congr rfl
        intro u _
        apply congrArg ψ
        change squareCentrePhase a μ δ 0 M D E (y*u) y=_
        simp only [squareCentrePhase,zero_mul,add_zero,A]
        field_simp
        ring
      rw [←sum]
      exact squareCentre_openDifference ψ μ δ y unit zero (fun s ↦ g s y)
  have err : ‖(∑ y,S y)-∑ y,L y‖≤6*q := by
    rw [←Finset.sum_sub_distrib]
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum (fun y _ ↦ diff y)).trans
    calc
      _ ≤ ∑ y : k, ((if y=0 then q else 0)+5) := Finset.sum_le_sum (fun y _ ↦ by by_cases hy : y=0 <;> simp [hy])
      _ = 6*q := by simp [Finset.sum_add_distrib,q];ring
  change ‖∑ y,S y‖≤8*q
  calc
    _ = ‖((∑ y,S y)-∑ y,L y)+∑ y,L y‖ := by rw [sub_add_cancel]
    _ ≤ ‖(∑ y,S y)-∑ y,L y‖+‖∑ y,L y‖ := norm_add_le .. 
    _ ≤ _ := by linarith [show ‖∑ y,L y‖≤2*q from ray]

end DimensionGrowth
