/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence
import Mathlib.Algebra.MvPolynomial.Funext

/-! Choosing test vectors for a section contained in a hypersurface.
The pivot coordinates of one vector are prescribed. Each other row
may be taken outside the hypersurface while keeping the pivot block
invertible. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped BigOperators
namespace DimensionGrowth

variable {k : Type} [Field k] {r s n : ℕ}

def chartVector (e : Fin r ⊕ Fin s ≃ Fin n) (h : Vec k r) (u : Vec k s) : Vec k n :=
  Sum.elim h u ∘ e.symm

omit [Field k] in
theorem chartVector_parts (e : Fin r ⊕ Fin s ≃ Fin n) (x : Vec k n) :
    chartVector e (x ∘ e ∘ Sum.inl) (x ∘ e ∘ Sum.inr) = x := by
  funext j
  obtain ⟨j, rfl⟩ := e.surjective j
  cases j <;> simp [chartVector]

theorem chartVector_mem (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec k (r*s)) (h : Vec k r) :
    chartVector e h (fun j ↦ ∑ i, h i * W (finProdFinEquiv (i,j))) ∈ chartSection e W := by
  intro j; simp [chartVector]

/-- Fixing the pivot coordinates gives a polynomial in the s remaining
coordinates of the original vector. -/
def chartTailPolynomial (e : Fin r ⊕ Fin s ≃ Fin n) (h : Vec k r) (F : Poly k n) : Poly k s :=
  aeval (Sum.elim (C ∘ h) X ∘ e.symm) F

theorem eval_chartTailPolynomial (e : Fin r ⊕ Fin s ≃ Fin n) (h : Vec k r) (F : Poly k n) (u : Vec k s) :
    eval u (chartTailPolynomial e h F) = eval (chartVector e h u) F := by
  change aeval (R := k) u (aeval _ F) = _
  rw [comp_aeval_apply, MvPolynomial.aeval_eq_eval]
  congr 2
  funext j
  obtain ⟨j, rfl⟩ := e.surjective j
  cases j <;> simp [chartVector]

/-- The chosen matrix has one prescribed row H. For every other row
the restriction of F to the corresponding affine s-plane is nonzero.
All choices are geometric and need no bound on their height. -/
theorem hypersurfaceTestFrame [Infinite k] (e : Fin r ⊕ Fin s ≃ Fin n) (H : Vec k r)
    (i₀ : Fin r) (hi : H i₀ ≠ 0) (F : Poly k n) (hn : F ≠ 0) :
    ∃ B : Matrix (Fin r) (Fin r) k, B i₀ = H ∧ IsUnit B.det ∧
      ∀ a ≠ i₀, chartTailPolynomial e (B a) F ≠ 0 := by
  classical
  let idx (i : Fin r) (l : Fin n) := finProdFinEquiv (i,l)
  let P : Matrix (Fin r) (Fin r) (Poly k (r*n)) :=
    (Matrix.of fun i j ↦ X (idx i (e (.inl j)))).updateRow i₀ (C ∘ H)
  let B (z : Vec k (r*n)) : Matrix (Fin r) (Fin r) k :=
    (Matrix.of fun i j ↦ z (idx i (e (.inl j)))).updateRow i₀ H
  have det (z : Vec k (r*n)) : eval z P.det = (B z).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = i₀ <;> simp [P, B, h, Matrix.updateRow_apply, RingHom.mapMatrix_apply]
  have hdet : P.det ≠ 0 := by
    let z (p : Fin (r*n)) : k :=
      let q := finProdFinEquiv.symm p
      Sum.elim ((1 : Matrix (Fin r) (Fin r) k) q.1) (fun _ ↦ 0) (e.symm q.2)
    have id : (Matrix.of fun i j ↦ z (idx i (e (.inl j)))) = (1 : Matrix (Fin r) (Fin r) k) := by
      ext i j
      simp only [z, idx, Matrix.of_apply, Equiv.symm_apply_apply, Sum.elim_inl]
      rw [show finProdFinEquiv.symm (finProdFinEquiv (i, e (.inl j))) = (i, e (.inl j)) from
        Equiv.symm_apply_apply _ _]
    have nz : (B z).det ≠ 0 := by
      change ((Matrix.of fun i j ↦ z (idx i (e (.inl j)))).updateRow i₀ H).det ≠ 0
      rw [id, ← Matrix.cramer_transpose_apply]
      simpa only [Matrix.transpose_one, Matrix.cramer_one, one_apply_eq_self] using hi
    exact fun zero ↦ nz (by rw [← det, zero, map_zero])
  have good (i : Fin r) : rename (idx i) F ≠ 0 := by
    apply (map_ne_zero_iff _ (rename_injective _ (fun a b h ↦ ?_))).mpr hn
    exact congrArg Prod.snd (finProdFinEquiv.injective h)
  let G := P.det * ∏ i, rename (idx i) F
  have ng : G ≠ 0 := mul_ne_zero hdet (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ good i))
  obtain ⟨z, hz⟩ : ∃ z, eval z G ≠ 0 := by
    by_contra! h; exact ng (MvPolynomial.funext fun z ↦ (h z).trans (map_zero _).symm)
  simp only [G, map_mul, map_prod, det, eval_rename, ne_eq, mul_eq_zero, not_or] at hz
  refine ⟨B z, Matrix.updateRow_self, isUnit_iff_ne_zero.mpr hz.1, ?_⟩
  intro i h zero
  let y := z ∘ idx i
  have bi : B z i = y ∘ e ∘ Sum.inl := Matrix.updateRow_ne h
  have val := eval_chartTailPolynomial e (B z i) F (y ∘ e ∘ Sum.inr)
  rw [zero, map_zero, bi, chartVector_parts] at val
  exact (Finset.prod_ne_zero_iff.mp hz.2 i (Finset.mem_univ i)) val.symm

end DimensionGrowth
