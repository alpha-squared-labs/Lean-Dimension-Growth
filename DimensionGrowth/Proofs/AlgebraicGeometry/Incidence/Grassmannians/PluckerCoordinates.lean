/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.ScalarLattice
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.BlockMinors
import Mathlib.LinearAlgebra.Basis.SMul

/-! Balancing the entire Plücker tuple by a single rescaling, and
recovering a rational projective height from complex algebraic integers. -/

public noncomputable section
open Module Matrix NumberField
open scoped BigOperators

namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K]

/-- The relative height is independent of the finite type indexing the
basis. Changing that order in both rows and columns preserves each minor. -/
theorem planeHeight_eq_basisMinors {n : ℕ} (U : Submodule K (Vec K n))
    {I : Type} [Fintype I] [DecidableEq I] (b : Basis I K U) :
    planeHeight U = Height.mulHeight (rowMinor (Matrix.of fun i ↦ (b i : Vec K n))) := by
  classical
  let e := Fintype.equivFin I
  let a := b.reindex e
  rw [planeHeight_eq_minors U a]
  let minor := rowMinor (Matrix.of fun i ↦ (b i : Vec K n))
  let cols : (Fin (Fintype.card I) → Fin n) ≃ (I → Fin n) :=
    Equiv.arrowCongr e.symm (Equiv.refl _)
  have eq (c : Fin (Fintype.card I) → Fin n) :
      (Matrix.of fun i j ↦ (a i : Vec K n) (c j)).det = minor (cols c) := by
    let A := (Matrix.of fun i ↦ (b i : Vec K n)).submatrix id (cols c)
    have h : Matrix.of (fun i j ↦ (a i : Vec K n) (c j)) = A.submatrix e.symm e.symm := by
      ext i j
      simp [a, A, cols, Basis.reindex_apply]
    rw [h, Matrix.det_submatrix_equiv_self]
    rfl
  rw [funext eq]
  exact Height.mulHeight_comp_equiv cols minor

/-- A common scalar on all Plücker coordinates can be realized by
scaling one row of a positive-rank basis. This makes all minors integral
and bounds their d-th powers at every archimedean place by the height. -/
theorem balancedPluckerBasis (K : Type) [Field K] [NumberField K] :
    ∃ a ≥ (1 : ℝ), ∀ (n r : ℕ), 0 < r → ∀ (U : Submodule K (Vec K n)) (_ : Basis (Fin r) K U),
      ∃ b : Basis (Fin r) K U, ∀ c : Fin r → Fin n,
        let p := rowMinor (Matrix.of fun i ↦ (b i : Vec K n)) c
        IsIntegral ℤ p ∧ ∀ v : InfinitePlace K, v p ^ finrank ℚ K ≤ a * planeHeight U := by
  classical
  obtain ⟨a, ha, balance⟩ := balancedIntegralTuple K
  refine ⟨a, ha, ?_⟩
  intro n r hpos U b
  let A := Matrix.of fun i ↦ (b i : Vec K n)
  let p := rowMinor A
  let e := Fintype.equivFin (Fin r → Fin n)
  let z := p ∘ e.symm
  have height : Height.mulHeight z = planeHeight U :=
    (Height.mulHeight_comp_equiv e.symm p).trans (planeHeight_eq_basisMinors U b).symm
  by_cases zero : z = 0
  · refine ⟨b, fun c ↦ ?_⟩
    have h : p c = 0 := by simpa [z] using congrFun zero (e c)
    change IsIntegral ℤ (p c) ∧ ∀ v : InfinitePlace K, v (p c) ^ finrank ℚ K ≤ a * planeHeight U
    rw [h]
    refine ⟨isIntegral_zero, fun v ↦ ?_⟩
    rw [map_zero, zero_pow (finrank_pos (R := ℚ) (M := K)).ne']
    exact mul_nonneg (zero_le_one.trans ha) (Height.mulHeight_pos _).le
  obtain ⟨s, box⟩ := balance _ z zero
  let i₀ : Fin r := ⟨0, hpos⟩
  let u (i : Fin r) : Kˣ := if i = i₀ then s else 1
  let D := Matrix.diagonal (fun i ↦ (u i : K))
  have changeBasis : Matrix.of (fun i ↦ (b.unitsSMul u i : Vec K n)) = D * A := by
    ext i j
    simp [A, D, Matrix.diagonal_mul, Basis.unitsSMul_apply, Units.smul_def]
  have det : D.det = (s : K) := by simp [D, Matrix.det_diagonal, u, apply_ite (fun t : Kˣ ↦ (t : K))]
  refine ⟨b.unitsSMul u, fun c ↦ ?_⟩
  dsimp only
  rw [changeBasis, rowMinor_mul_left, det]
  have h : (s • z) (e c) = (s : K) * p c := by simp [z, Units.smul_def]
  exact ⟨h ▸ box.1 (e c), fun v ↦ by simpa only [h, height] using box.2 (e c) v⟩

/-- A rational tuple whose complex coordinates are integral over ℤ and
bounded in norm by H has projective height at most H for H ≥ 1. -/
theorem rationalHeight_le_of_integral_complex {I : Type*} [Finite I] (y : I → ℚ) {H : ℝ}
    (one : 1 ≤ H) (h : ∀ i, IsIntegral ℤ ((y i : ℚ) : ℂ) ∧ ‖((y i : ℚ) : ℂ)‖ ≤ H) :
    Height.mulHeight y ≤ H := by
  let w (i) : 𝓞 ℚ := ⟨y i, isIntegral_ratCast_iff.mp (h i).1⟩
  have bound := tupleHeight_le_house w one (fun i v ↦ by
    change v (y i) ≤ H
    simpa [Rat.infinitePlace_apply, Complex.norm_ratCast, Rat.cast_abs] using (h i).2)
  change Height.mulHeight y ≤ H ^ finrank ℚ ℚ at bound
  simpa only [finrank_self, pow_one] using bound

end DimensionGrowth
