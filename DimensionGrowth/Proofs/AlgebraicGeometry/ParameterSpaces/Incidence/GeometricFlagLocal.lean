/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.TransverseFlagBorder
public import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.Algebra.Order.AbsoluteValue.Int

/-! Local Grassmann coordinates for the transverse determinant. Choosing a
maximal minor separately at each absolute value costs no field-dependent
basis constant. -/

public noncomputable section
open Matrix
namespace DimensionGrowth

private theorem border_rowChange {k α β : Type} [Field k] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (U : Matrix α α k) (W : Matrix α β k) (M : Matrix β β k) :
    (fromBlocks 0 (U*W) (U*W)ᵀ M).det = U.det^2 * (fromBlocks 0 W Wᵀ M).det := by
  let P : Matrix (α ⊕ β) (α ⊕ β) k := fromBlocks U 0 0 1
  have eq : fromBlocks 0 (U*W) (U*W)ᵀ M = P * fromBlocks 0 W Wᵀ M * Pᵀ := by
    simp [P,fromBlocks_transpose,fromBlocks_multiply,transpose_mul]
  rw [eq,det_mul,det_mul,det_transpose]
  simp only [P,det_fromBlocks_zero₂₁,det_one,mul_one]; ring

/-- In the chart of a maximal ordered Plücker coordinate all entries of the
normalized row frame have absolute value at most one. -/
theorem localGrassmannFrame {k α ν : Type} [Field k] [Fintype α] [DecidableEq α]
    [Fintype ν] (v : AbsoluteValue k ℝ) (W : Matrix α ν k) (nonzero : rowMinor W ≠ 0) :
    ∃ (U : Matrix α α k) (V : Matrix α ν k), W = U*V ∧
      v U.det = ⨆ j, v (rowMinor W j) ∧ ∀ i j, v (V i j) ≤ 1 := by
  classical
  obtain ⟨j₀,h₀⟩ := Function.ne_iff.mp nonzero
  let : Nonempty (α → ν) := ⟨j₀⟩
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j ↦ v (rowMinor W j))
  let U := W.submatrix id j
  have pos : 0 < v U.det := (v.pos h₀).trans_le ((Finite.le_ciSup (fun t ↦ v (rowMinor W t)) j₀).trans_eq hj.symm)
  have unit : IsUnit U.det := isUnit_iff_ne_zero.mpr fun z ↦ (by simp [z] at pos)
  refine ⟨U,U⁻¹*W,(U.mul_nonsing_inv_cancel_left W unit).symm,hj,?_⟩
  intro i a
  have eq : U.updateCol i (W.col a) = W.submatrix id (Function.update j i a) := by
    ext p q
    by_cases h : q = i
    · subst q; simp [Matrix.updateCol,Matrix.col]
    · simp [Matrix.updateCol,h,U]
  have cr := congrFun (U.det_smul_inv_mulVec_eq_cramer (W.col a) unit) i
  change U.det * (U⁻¹ * W) i a = _ at cr
  rw [Matrix.cramer_apply,eq] at cr
  have bound : v (U.det * (U⁻¹ * W) i a) ≤ v U.det := by
    rw [cr]
    exact (Finite.le_ciSup (fun t ↦ v (rowMinor W t)) (Function.update j i a)).trans_eq hj.symm
  rw [map_mul] at bound
  exact (mul_le_mul_iff_right₀ pos).mp (bound.trans_eq (mul_one _).symm)

/-- Every signed Leibniz term has exactly the transverse power after
estimating its rows and columns separately. -/
private theorem border_permutation_bound {k : Type} [Field k] {s R : ℕ}
    (v : AbsoluteValue k ℝ) (W : Matrix (Fin s) (Fin s ⊕ Fin R) k)
    (D : Matrix (Fin s ⊕ Fin R) (Fin s ⊕ Fin R) k) {T : ℝ} (pos : 0 < T)
    (normals : ∀ i j, v (W i j) ≤ 1) (tensor : ∀ i j, v (D i j) ≤ T)
    (σ : Equiv.Perm (Fin s ⊕ (Fin s ⊕ Fin R))) :
    v (Equiv.Perm.sign σ • ∏ i, fromBlocks 0 W Wᵀ D (σ i) i) ≤ T^R := by
  let u : Fin s ⊕ (Fin s ⊕ Fin R) → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ T)
  let w : Fin s ⊕ (Fin s ⊕ Fin R) → ℝ := Sum.elim (fun _ ↦ T⁻¹) (fun _ ↦ 1)
  have bound (i j) : v (fromBlocks 0 W Wᵀ D i j) ≤ u i*w j := by
    rcases i with i | i <;> rcases j with j | j
    · simp [u,w,(inv_pos.mpr pos).le]
    · simpa [u,w] using normals i j
    · simpa [u,w,pos.ne'] using normals j i
    · simpa [u,w] using tensor i j
  rw [v.map_units_int_smul,map_prod]
  calc _ ≤ ∏ i, u (σ i)*w i := Finset.prod_le_prod₀ (fun i _ ↦ v.nonneg _) (fun i _ ↦ bound _ _)
       _ = (∏ i, u i) * ∏ i, w i := by rw [Finset.prod_mul_distrib,Equiv.prod_comp]
       _ = T^R := by simp [u,w,Fintype.prod_sum_type,pow_add,mul_comm]; field_simp

/-- At every archimedean place the cost is just the factorial of the
border size. At each nonarchimedean place the corresponding cost is one. -/
theorem geometricFlag_localBorder {k : Type} [Field k] {s R n : ℕ}
    (v : AbsoluteValue k ℝ) (W : Matrix (Fin s) (Fin n) k) (nonzero : rowMinor W ≠ 0)
    (D : Matrix (Fin n) (Fin n) k) {T : ℝ} (pos : 0 < T) (tensor : ∀ i j, v (D i j) ≤ T)
    (c : Fin s ⊕ Fin R → Fin n) :
    let B := (fromBlocks 0 (W.submatrix id c) (W.submatrix id c)ᵀ (D.submatrix c c)).det
    let P := ⨆ j, v (rowMinor W j)
    v B ≤ ((s+(s+R)).factorial:ℝ)*P^2*T^R ∧
      (IsNonarchimedean v → v B ≤ P^2*T^R) := by
  obtain ⟨U,V,factor,det,small⟩ := localGrassmannFrame v W nonzero
  let W' := V.submatrix id c
  let M := D.submatrix c c
  have changeRows : W.submatrix id c = U*W' := by rw [factor]; rfl
  have bound (σ) := border_permutation_bound v W' M pos (fun i j ↦ small i (c j))
    (fun i j ↦ tensor (c i) (c j)) σ
  dsimp only
  rw [changeRows,border_rowChange,map_mul,map_pow,det]
  constructor
  · have q : v (fromBlocks 0 W' W'ᵀ M).det ≤ ((s+(s+R)).factorial:ℝ)*T^R := by
      rw [Matrix.det_apply]
      exact (v.sum_le _ _).trans ((Finset.sum_le_sum (fun σ _ ↦ bound σ)).trans_eq
        (by simp [Fintype.card_perm,Fintype.card_sum]))
    exact (mul_le_mul_of_nonneg_left q (sq_nonneg _)).trans_eq (by ring)
  · intro hn
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [Matrix.det_apply]
    exact hn.apply_sum_univ_le.trans (ciSup_le bound)

end DimensionGrowth
