/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Multiplicity of the Hessian minors on a rational hyperplane.
Multilinearity in the rows gives the multiplicity in the polynomial ring
before evaluating at any point. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Finset
namespace DimensionGrowth

private theorem mixedRows_det_zero {k : Type*} [Field k] {s : ℕ} (A B : Mat k s)
    (T : Finset (Fin s)) (low : A.rank < Tᶜ.card) :
    (Matrix.of (T.piecewise (fun i ↦ B i) (fun i ↦ A i))).det = 0 := by
  classical
  by_contra nz
  let U := (Tᶜ : Finset (Fin s))
  let R := A.submatrix (fun i : ↥U ↦ i.val) id
  have hi := (linearIndependent_rows_of_det_ne_zero nz).comp
    (fun i : ↥U ↦ i.val) Subtype.val_injective
  have same : (Matrix.of (T.piecewise (fun i ↦ B i) (fun i ↦ A i))).row ∘ (fun i : ↥U ↦ i.val) = R.row := by
    funext i j
    have miss : i.val ∉ T := Finset.mem_compl.mp i.property
    change T.piecewise (fun j ↦ B j) (fun j ↦ A j) i.val j = A i.val j
    simp [Finset.piecewise, miss]
  rw [same] at hi
  have le := A.rank_submatrix_le (fun i : ↥U ↦ i.val) id
  change R.rank ≤ A.rank at le
  rw [hi.rank_matrix, Fintype.card_coe] at le
  exact low.not_ge le

/-- If a polynomial matrix has rank at most r after specialization at
every point, then adding a matrix whose entries have a common factor L
makes its s-by-s determinant divisible by L^(s-r). -/
theorem det_dvd_of_lowRankSpecializations {k : Type*} [Field k] [Infinite k] {n s r : ℕ}
    (A B : Mat (Poly k n) s) (L : Poly k n)
    (low : ∀ x : Vec k n, (A.map (eval x)).rank ≤ r) :
    L^(s-r) ∣ (L • B + A).det := by
  classical
  let D := (detRowAlternating :
    (Fin s → Poly k n) [⋀^Fin s]→ₗ[Poly k n] Poly k n).toMultilinearMap
  change L^(s-r) ∣ D ((fun i ↦ (L • B) i) + (fun i ↦ A i))
  rw [D.map_add_univ]
  apply Finset.dvd_sum
  intro T _
  have split : T.piecewise (fun i ↦ (L • B) i) (fun i ↦ A i) =
      fun i ↦ (if i ∈ T then L else 1) • (T.piecewise B A i) := by
    funext i j
    by_cases hi : i ∈ T <;> simp [Finset.piecewise, hi]
  rw [split, D.map_smul_univ]
  simp only [RingHom.id_apply, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, smul_eq_mul]
  by_cases enough : s-r ≤ T.card
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ enough) _
  have van : (Matrix.of (T.piecewise (fun i ↦ B i) (fun i ↦ A i))).det = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [(eval x).map_det, map_zero]
    have mapped : (Matrix.of (T.piecewise (fun i ↦ B i) (fun i ↦ A i))).map (eval x) =
        Matrix.of (T.piecewise (fun i ↦ (B.map (eval x)) i) (fun i ↦ (A.map (eval x)) i)) := by
      ext i j
      by_cases hi : i ∈ T <;> simp [Finset.piecewise, hi]
    refine (congrArg Matrix.det mapped).trans (mixedRows_det_zero _ _ _ ?_)
    rw [Finset.card_compl, Fintype.card_fin]
    have := low x
    omega
  change _ ∣ _ * (Matrix.of (T.piecewise (fun i ↦ B i) (fun i ↦ A i))).det
  rw [van, mul_zero]
  exact dvd_zero _

/-- Every original order-s Hessian minor has the full hyperplane factor
of order s-r. The chosen row and column maps need not be injective. -/
theorem hessianFlag_minor_dvd {k : Type} [Field k] [Infinite k] {n s r : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) (a : Vec k n) (nonzero : a ≠ 0)
    (low : ∀ x : Vec k n, a ⬝ᵥ x = 0 → (hessian F x).rank ≤ r)
    (rows cols : Fin s → Fin n) :
    (linForm a)^(s-r) ∣
      (Matrix.of (fun i j ↦ pderiv (rows i) (pderiv (cols j) F))).det := by
  classical
  obtain ⟨j, haj⟩ := Function.ne_iff.mp nonzero
  let u : Vec k n := Pi.single j (a j)⁻¹
  change a j ≠ 0 at haj
  have transverse : a ⬝ᵥ u = 1 := by simp [u, haj]
  let M := Matrix.of (fun i j ↦ pderiv (rows i) (pderiv (cols j) F))
  let B := ((hessian F u).submatrix rows cols).map (C : k →+* Poly k n)
  let L := linForm a
  let A := M - L • B
  change L^(s-r) ∣ M.det
  rw [show M = L • B + A by dsimp only [A]; abel]
  apply det_dvd_of_lowRankSpecializations
  intro x
  let scale := a ⬝ᵥ x
  have eq : eval x L = scale := by simp [L, scale, linForm, dotProduct]
  have lies : a ⬝ᵥ (x - scale • u) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, transverse, smul_eq_mul, mul_one, sub_self]
  have H : hessian F (x - scale • u) = hessian F x - scale • hessian F u := by
    simp only [← cubicHessianMap_apply hom, map_sub, map_smul]
  have mapped : A.map (eval x) = (hessian F (x - scale • u)).submatrix rows cols := by
    rw [H]
    ext i j
    simp [A, B, M, Matrix.smul_apply, eq, smul_eq_mul, hessian]
  rw [mapped]
  exact ((hessian F _).rank_submatrix_le rows cols).trans (low _ lies)

end DimensionGrowth
