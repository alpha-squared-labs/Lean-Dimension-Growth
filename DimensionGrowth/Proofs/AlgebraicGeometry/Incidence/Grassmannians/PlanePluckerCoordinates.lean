/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RationalFrame
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Normalized Plücker coordinates for a projective plane in a
six-dimensional vector space. Replacing one or two pivot columns of
the frame [I | W] reads off respectively an entry or a two-row minor. -/

@[expose] public noncomputable section
open Matrix
namespace DimensionGrowth

variable {k : Type} [Field k]

def planeChartPlucker (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (W : Vec k 9) : (Fin 3 → Fin 6) → k :=
  rowMinor (Matrix.of fun i j ↦ Sum.elim ((1 : Matrix (Fin 3) (Fin 3) k) i) ((entryMatrix W) i) (e.symm j))

private def singleColumn (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (i j l : Fin 3) : Fin 6 :=
  if l = i then e (.inr j) else e (.inl l)

private def doubleColumn (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (i h j l m : Fin 3) : Fin 6 :=
  if m = i then e (.inr j) else if m = h then e (.inr l) else e (.inl m)

theorem planePlucker_entry (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (i j : Fin 3) :
    ∃ c : Fin 3 → Fin 6, ∀ W : Vec k 9, planeChartPlucker e W c = entryMatrix W i j := by
  refine ⟨singleColumn e i j, fun W ↦ ?_⟩
  fin_cases i <;> simp [planeChartPlucker, singleColumn, rowMinor, Matrix.det_fin_three]

theorem planePlucker_minor (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (i h j l : Fin 3) (ne : i ≠ h) :
    ∃ c : Fin 3 → Fin 6, ∀ W : Vec k 9, planeChartPlucker e W c =
      entryMatrix W i j * entryMatrix W h l - entryMatrix W i l * entryMatrix W h j := by
  refine ⟨doubleColumn e i h j l, fun W ↦ ?_⟩
  fin_cases i <;> fin_cases h <;>
    simp_all [planeChartPlucker, doubleColumn, rowMinor, Matrix.det_fin_three] <;> ring

theorem planeChartPlucker_injective (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) :
    Function.Injective (planeChartPlucker (k := k) e) := by
  intro W V eq
  funext m
  obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).surjective m
  obtain ⟨c, coord⟩ := planePlucker_entry (k := k) e i j
  exact (coord W).symm.trans ((congrFun eq c).trans (coord V))

private theorem forall_row_proportional (A : Matrix (Fin 3) (Fin 3) k)
    (minor : ∀ i h j l, i ≠ h → A i j * A h l - A i l * A h j = 0) :
    ∃ α v : Vec k 3, ∀ i j, A i j = α i * v j := by
  classical
  by_cases existsPivot : ∃ h l, A h l ≠ 0
  · obtain ⟨h, l, nz⟩ := existsPivot
    refine ⟨fun i ↦ A i l / A h l, A h, fun i j ↦ ?_⟩
    by_cases eq : i = h
    · simp [eq, nz]
    have det := sub_eq_zero.mp (minor i h j l eq)
    field_simp
    exact det
  · push Not at existsPivot
    exact ⟨0, 0, fun i j ↦ by simp [existsPivot]⟩

/-- In a two-parameter affine slice of a projective Plücker plane,
each coefficient matrix of the normalized frame has rank at most one.
The determinant identities are tested at the parameters zero, one
and minus one on the two coordinate lines. -/
theorem planePlucker_affineDirections [CharZero k] (e : Fin 3 ⊕ Fin 3 ≃ Fin 6)
    (W : k → k → Vec k 9) (p b c : (Fin 3 → Fin 6) → k)
    (affine : ∀ s t j, planeChartPlucker e (W s t) j = p j + s*b j + t*c j) :
    ∃ a u d v : Vec k 3, ∀ s t i j,
      entryMatrix (W s t) i j = entryMatrix (W 0 0) i j + s*(a i*u j) + t*(d i*v j) := by
  choose first entries using planePlucker_entry (k := k) e
  let B := Matrix.of fun i j ↦ b (first i j)
  let C := Matrix.of fun i j ↦ c (first i j)
  let A : Matrix (Fin 3) (Fin 3) k := entryMatrix (W 0 0)
  have entry (s t i j) : entryMatrix (W s t) i j = A i j + s*B i j + t*C i j := by
    have base : A i j = p (first i j) := by
      simpa only [zero_mul, add_zero] using (entries i j (W 0 0)).symm.trans (affine 0 0 _)
    rw [base, ← entries i j (W s t), affine]
    rfl
  have lines (i h j l : Fin 3) (ne : i ≠ h) :
      (B i j*B h l - B i l*B h j = 0) ∧ (C i j*C h l - C i l*C h j = 0) := by
    obtain ⟨m, coord⟩ := planePlucker_minor (k := k) e i h j l ne
    have det (s t) := (coord (W s t)).symm.trans (affine s t m)
    simp only [entry] at det
    constructor
    · have twice : 2*(B i j*B h l - B i l*B h j) = 0 := by
        linear_combination det 1 0 + det (-1) 0 - 2 * det 0 0
      exact (mul_eq_zero.mp twice).resolve_left (by norm_num)
    · have twice : 2*(C i j*C h l - C i l*C h j) = 0 := by
        linear_combination det 0 1 + det 0 (-1) - 2 * det 0 0
      exact (mul_eq_zero.mp twice).resolve_left (by norm_num)
  obtain ⟨a, u, hb⟩ := forall_row_proportional B fun i h j l ne ↦ (lines i h j l ne).1
  obtain ⟨d, v, hc⟩ := forall_row_proportional C fun i h j l ne ↦ (lines i h j l ne).2
  exact ⟨a, u, d, v, fun s t i j ↦ by rw [entry, hb, hc]⟩

end DimensionGrowth
