/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.PluckerCoordinates
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Trace.Basic

/-! Integral-basis restriction of a K-matrix. The trace-dual basis
diagonalizes it over the complex embeddings. Clearing the fixed trace
denominators makes the changes of coordinates integral. -/

@[expose] public noncomputable section
open Module Matrix NumberField
open scoped BigOperators

namespace DimensionGrowth

variable (K : Type) [Field K] [NumberField K]

/-- The rational rows corresponding to all integral-basis multiples of
the rows of A, in the original integral basis of K. -/
def traceCoordinateMatrix {r n : ℕ} (A : Matrix (Fin r) (Fin n) K) :
    Matrix (Fin r × Fin (finrank ℚ K)) (Fin n × Fin (finrank ℚ K)) ℚ :=
  Matrix.of fun p q ↦ (fieldIntegralBasis K).repr
    (fieldIntegralBasis K p.2 * A p.1 q.1) q.2

/-- If each maximal minor of A is integral and has absolute value
at most R at every archimedean place, all rational minors after
restriction of scalars admit a single integral scaling of size O(R^d).
The scaling and implied constant depend only on K, n and r. -/
theorem traceCoordinateMinors (n r : ℕ) :
    ∃ z : ℚ, z ≠ 0 ∧ ∃ C ≥ (1 : ℝ), ∀ (A : Matrix (Fin r) (Fin n) K) (R : ℝ), 0 ≤ R →
      (∀ f : Fin r → Fin n, IsIntegral ℤ (rowMinor A f) ∧
        ∀ v : InfinitePlace K, v (rowMinor A f) ≤ R) →
      ∀ c, let x := z * rowMinor (traceCoordinateMatrix K A) c
           IsIntegral ℤ (x : ℂ) ∧ ‖(x : ℂ)‖ ≤ C * R ^ finrank ℚ K := by
  classical
  let d := finrank ℚ K
  let b := fieldIntegralBasis K
  let σ : Fin d ≃ (K →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq (AlgHom.card ℚ K ℂ)).symm
  obtain ⟨D, hD, clear⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image b.traceDual)
  have integralDual (k) : IsIntegral ℤ ((D : K) * b.traceDual k) := by
    simpa only [zsmul_eq_mul] using clear _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  let S : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ := Matrix.of fun p q ↦
    if p.1 = q.1 then σ q.2 (b p.2) else 0
  let T : Matrix (Fin n × Fin d) (Fin n × Fin d) ℂ := Matrix.of fun p q ↦
    if p.1 = q.1 then σ p.2 ((D : K) * b.traceDual q.2) else 0
  have hS : IsIntegral ℤ S.det := by
    apply IsIntegral.det
    intro p q
    by_cases eq : p.1 = q.1
    · simpa [S, eq] using (fieldIntegralBasis_integral K p.2).map (σ q.2)
    · simpa [S, eq] using (isIntegral_zero : IsIntegral ℤ (0 : ℂ))
  have hT (p q) : IsIntegral ℤ (T p q) := by
    by_cases eq : p.1 = q.1
    · simpa [T, eq] using (integralDual q.2).map (σ p.2)
    · simpa [T, eq] using (isIntegral_zero : IsIntegral ℤ (0 : ℂ))
  obtain ⟨C, hC, bounds⟩ := blockMinor_integral_bound S T hS hT
  let m := Fintype.card (Fin r × Fin d)
  refine ⟨(D : ℚ) ^ m, pow_ne_zero _ (Int.cast_ne_zero.mpr hD), C, hC, ?_⟩
  intro A R hR hA
  let X (s : Fin d) := A.map (σ s).toRingHom
  have hX (s) (f : Fin r → Fin n) :
      IsIntegral ℤ ((X s).submatrix id f).det ∧ ‖((X s).submatrix id f).det‖ ≤ R := by
    change IsIntegral ℤ (rowMinor (A.map _) f) ∧ ‖rowMinor (A.map _) f‖ ≤ R
    rw [rowMinor_map]
    exact ⟨(hA f).1.map (σ s), (hA f).2 (InfinitePlace.mk (σ s).toRingHom)⟩
  have leftBlock (i l j t) : (S * blockDiagonal X) (i, l) (j, t) =
      σ t (b l) * σ t (A i j) := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, S, blockDiagonal_apply, X, ite_mul, mul_ite]
  have traceCoord (x : K) (k) : b.repr x k = Algebra.trace ℚ K (x * b.traceDual k) := by
    simpa only [Basis.traceDual_traceDual, Algebra.traceForm_apply] using b.traceDual.traceDual_repr_apply x k
  have matrixEq : ((D : ℚ) • traceCoordinateMatrix K A).map (algebraMap ℚ ℂ) =
      S * blockDiagonal X * T := by
    ext ⟨i, l⟩ ⟨j, k⟩
    change (algebraMap ℚ ℂ) ((D : ℚ) * b.repr (b l * A i j) k) = _
    rw [traceCoord, map_mul, trace_eq_sum_embeddings ℂ, ← Equiv.sum_comp σ
      (fun φ : K →ₐ[ℚ] ℂ ↦ φ (b l * A i j * b.traceDual k)), Finset.mul_sum, Matrix.mul_apply,
      Fintype.sum_prod_type]
    simp only [leftBlock, T, Matrix.of_apply, mul_ite, mul_zero, map_intCast, map_mul]
    ring_nf
    simp
  intro c
  have bound := bounds X R hR hX c
  have eq : rowMinor (S * blockDiagonal X * T) c =
      (algebraMap ℚ ℂ) ((D : ℚ) ^ m * rowMinor (traceCoordinateMatrix K A) c) := by
    rw [← matrixEq, rowMinor_map]
    exact congrArg (algebraMap ℚ ℂ) (Matrix.det_smul ((traceCoordinateMatrix K A).submatrix id c) (D : ℚ))
  change IsIntegral ℤ (rowMinor _ c) ∧ ‖rowMinor _ c‖ ≤ _ at bound
  rw [eq] at bound
  simpa only [Fintype.card_fin, d, eq_ratCast] using bound

end DimensionGrowth
