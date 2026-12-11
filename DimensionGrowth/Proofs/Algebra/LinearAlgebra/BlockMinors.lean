/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RationalFrame

/-! Maximal minors of a direct sum of conjugate planes. A nonzero minor
uses exactly the dimension of each block in columns from that block. -/

public noncomputable section
open Matrix
open scoped BigOperators

namespace DimensionGrowth

private theorem blockMinor_factor {m n d : Type*} [Fintype m] [DecidableEq m]
    [Fintype d] [DecidableEq d] (B : d → Matrix m n ℂ) (f : m × d → n × d) :
    let M := (blockDiagonal B).submatrix id f
    M.det = 0 ∨ ∃ g : d → m → n,
      M.det = ∏ s, ((B s).submatrix id (g s)).det ∨
      M.det = -(∏ s, ((B s).submatrix id (g s)).det) := by
  classical
  intro M
  by_cases zero : M.det = 0
  · exact Or.inl zero
  right
  have compatible : ∃ σ : Equiv.Perm (m × d), ∀ i, (σ i).2 = (f i).2 := by
    by_contra! h
    apply zero
    rw [Matrix.det_apply]
    apply Finset.sum_eq_zero
    intro σ _
    obtain ⟨i, hi⟩ := h σ
    have val : M (σ i) i = 0 := by simp [M, blockDiagonal_apply, hi]
    rw [Finset.prod_eq_zero (f := fun j ↦ M (σ j) j) (Finset.mem_univ i) val, smul_zero]
  obtain ⟨σ, hσ⟩ := compatible
  let g (s : d) (i : m) := (f (σ.symm (i, s))).1
  let C (s : d) := (B s).submatrix id (g s)
  have blocks : M.submatrix id σ.symm = blockDiagonal C := by
    ext ⟨i, s⟩ ⟨j, t⟩
    have ht : (f (σ.symm (j, t))).2 = t := (hσ _).symm.trans (by rw [Equiv.apply_symm_apply])
    by_cases h : s = t <;> simp [M, C, g, Matrix.blockDiagonal_apply, ht, h]
  have eq := congrArg Matrix.det blocks
  rw [Matrix.det_permute', Matrix.det_blockDiagonal] at eq
  refine ⟨g, ?_⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ.symm) with pos | neg
  · left; simpa only [pos, Units.val_one, Int.cast_one, one_mul] using eq
  · right
    have h : -M.det = ∏ s, (C s).det := by simpa [neg] using eq
    exact (neg_eq_iff_eq_neg.mp h)

/-- Fixed integral changes of coordinates at the source and the target
preserve the bound by the product of the maximal-minor sizes of the
blocks. The multiplicative constant is chosen before the blocks. -/
theorem blockMinor_integral_bound {m n d P : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [Fintype d] [DecidableEq d] [Fintype P]
    (S : Matrix (m × d) (m × d) ℂ) (T : Matrix (n × d) P ℂ)
    (hS : IsIntegral ℤ S.det) (hT : ∀ i j, IsIntegral ℤ (T i j)) :
    ∃ C ≥ (1 : ℝ), ∀ (B : d → Matrix m n ℂ) (R : ℝ), 0 ≤ R →
      (∀ s (g : m → n), IsIntegral ℤ ((B s).submatrix id g).det ∧
        ‖((B s).submatrix id g).det‖ ≤ R) →
      ∀ c : m × d → P,
        IsIntegral ℤ (((S * blockDiagonal B * T).submatrix id c).det) ∧
        ‖((S * blockDiagonal B * T).submatrix id c).det‖ ≤ C * R ^ Fintype.card d := by
  classical
  let coeff (c : m × d → P) (f : m × d → n × d) := ∏ i, T (f i) (c i)
  let cost c := ‖S.det‖ * ∑ f, ‖coeff c f‖
  have hc c : 0 ≤ cost c := mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  refine ⟨1 + ∑ c, cost c, le_add_of_nonneg_right (Finset.sum_nonneg fun c _ ↦ hc c), ?_⟩
  intro B R hR hB c
  let minor (f : m × d → n × d) := ((blockDiagonal B).submatrix id f).det
  have hm f : IsIntegral ℤ (minor f) ∧ ‖minor f‖ ≤ R ^ Fintype.card d := by
    rcases blockMinor_factor B f with zero | ⟨g, hg⟩
    · change minor f = 0 at zero
      rw [zero, norm_zero]
      exact ⟨isIntegral_zero, pow_nonneg hR _⟩
    let u := ∏ s, ((B s).submatrix id (g s)).det
    have hu : IsIntegral ℤ u := (integralClosure ℤ ℂ).prod_mem fun s _ ↦ (hB s (g s)).1
    have bound : ‖u‖ ≤ R ^ Fintype.card d := by
      rw [show u = _ from rfl, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun s _ ↦ (hB s (g s)).2)
    change minor f = u ∨ minor f = -u at hg
    rcases hg with eq | eq
    · rw [eq]; exact ⟨hu, bound⟩
    · rw [eq, norm_neg]; exact ⟨hu.neg, bound⟩
  have eq : ((S * blockDiagonal B * T).submatrix id c).det =
      S.det * ∑ f, coeff c f * minor f := by
    rw [Matrix.mul_assoc]
    change (S * ((blockDiagonal B * T).submatrix id c)).det = _
    rw [Matrix.det_mul]
    exact congrArg (S.det * ·) (rowMinor_mul_right (blockDiagonal B) T c)
  rw [eq]
  refine ⟨hS.mul ((integralClosure ℤ ℂ).sum_mem fun f _ ↦
    ((integralClosure ℤ ℂ).prod_mem fun i _ ↦ hT (f i) (c i) : IsIntegral ℤ (coeff c f)).mul
      (hm f).1), ?_⟩
  rw [norm_mul]
  calc
    _ ≤ ‖S.det‖ * ∑ f, ‖coeff c f * minor f‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le ..) (norm_nonneg _)
    _ ≤ ‖S.det‖ * ∑ f, ‖coeff c f‖ * R ^ Fintype.card d := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact Finset.sum_le_sum fun f _ ↦ (norm_mul ..).le.trans
        (mul_le_mul_of_nonneg_left (hm f).2 (norm_nonneg _))
    _ = cost c * R ^ Fintype.card d := by rw [← Finset.sum_mul, ← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Finset.single_le_sum (fun i _ ↦ hc i) (Finset.mem_univ c)).trans (le_add_of_nonneg_left zero_le_one))
      (pow_nonneg hR _)

end DimensionGrowth
