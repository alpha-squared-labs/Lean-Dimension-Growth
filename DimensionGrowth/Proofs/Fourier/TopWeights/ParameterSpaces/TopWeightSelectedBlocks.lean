/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveWeightMultiplicity
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.IotaRealizableAbsIrrPurity
import StacksFrontier.LinearAlgebra.CharpolyDecomposition

/-! The representation on an arbitrary sum of diagonal blocks of a single
invariant flag, with its entire characteristic polynomial. -/
public noncomputable section
open Matrix Stacks.EtaleCohomology
open scoped Classical
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {G E : Type*} [Group G] [Field E] {r : ℕ} (Y : G →* GL (Fin r) E)
  (δ : Fin r → ℤ) (upper : ∀ g, IsGradedUpper δ (Y g).val) (J : Finset ℤ)
local notation "V" => Σ t : J, {j // δ j = t.val}

include upper in
private theorem diagonalBlock_mul (g h : G) (t : ℤ) :
    (Y (g*h)).val.toSquareBlock δ t = (Y g).val.toSquareBlock δ t * (Y h).val.toSquareBlock δ t := by
  ext i j
  rw [map_mul,Units.val_mul]
  change (∑ k, (Y g).val i.val k * (Y h).val k j.val) = ∑ k : {k // δ k = t}, _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun k ↦ δ k = t) (fun k ↦ (Y g).val i.val k * (Y h).val k j.val)]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun k _ ↦ ?_)
  rcases lt_or_gt_of_ne k.property with lo|hi
  · rw [upper g _ _ (lo.trans_eq i.property.symm),zero_mul]
  · rw [upper h _ _ (j.property.trans_lt hi),mul_zero]

private def selectedBlockMatrix : G →* Matrix (V) (V) E where
  toFun g := Matrix.blockDiagonal' (fun t : J ↦ (Y g).val.toSquareBlock δ t.val)
  map_one' := by
    rw [map_one,Units.val_one]
    simp only [Matrix.toBlock_one_self]
    exact Matrix.blockDiagonal'_one (α := E) (m' := fun t : J ↦ {j // δ j = t.val})
  map_mul' g h := by
    rw [← Matrix.blockDiagonal'_mul]
    exact congrArg Matrix.blockDiagonal' (funext fun t ↦ diagonalBlock_mul Y δ upper g h t.val)

include upper in
/-- Selected graded pieces form one continuous representation, with
characteristic polynomial the product of the selected block polynomials. -/
theorem exists_selectedBlockRepresentation [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace E]
    (continuous : Continuous Y) :
    ∃ (s : ℕ) (σ : G →* GL (Fin s) E), Continuous σ ∧ ∀ g,
      (σ g).val.charpoly = ∏ t ∈ J, ((Y g).val.toSquareBlock δ t).charpoly := by
  classical
  let e := Fintype.equivFin (V)
  let A := selectedBlockMatrix Y δ upper J
  let σ := (GeneralLinearGroup.reindex E e).toMonoidHom.comp A.toHomUnits
  have val (g : G) : (σ g).val = Matrix.reindex e e (A g) := rfl
  have hA : Continuous fun g ↦ A g := by
    change Continuous fun g ↦ Matrix.blockDiagonal' (fun t : J ↦ (Y g).val.toSquareBlock δ t.val)
    apply Continuous.matrix_blockDiagonal'
    exact continuous_pi fun t ↦ continuous_matrix fun i j ↦ (Units.continuous_val.comp continuous).matrix_elem i.val j.val
  have hσ : Continuous fun g ↦ (σ g).val := by
    simp only [val]
    exact continuous_matrix fun i j ↦ hA.matrix_elem (e.symm i) (e.symm j)
  refine ⟨_,σ,Units.continuous_iff.mpr ⟨hσ,?_⟩,fun g ↦ ?_⟩
  · simpa only [Function.comp_def,map_inv] using hσ.comp continuous_inv
  · rw [val,Matrix.charpoly_reindex]
    change (Matrix.blockDiagonal' (fun t : J ↦ (Y g).val.toSquareBlock δ t.val)).charpoly = _
    rw [← Finset.prod_coe_sort J]
    convert! Matrix.charpoly_blockDiagonal' (fun t : J ↦ (Y g).val.toSquareBlock δ t.val) using 2
    congr
    exact Subsingleton.elim _ _

/-- Filtering the roots of a product retains complete factors if the test is
constant on the roots of each factor. Multiplicities are preserved. -/
theorem roots_filter_pureFactors {T : Type*} (J : Finset T) (P : T → Polynomial ℂ)
    (nonzero : ∀ t, P t ≠ 0) (sel : ℂ → Prop) (keep : T → Prop) [DecidablePred sel] [DecidablePred keep]
    (pure : ∀ t z, z ∈ (P t).roots → (sel z ↔ keep t)) :
    (∏ t ∈ J, P t).roots.filter sel = (∏ t ∈ J.filter keep, P t).roots := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert t J ht ih =>
    have nz := Finset.prod_ne_zero_iff.mpr (fun s (_ : s ∈ J) ↦ nonzero s)
    rw [Finset.prod_insert ht,Polynomial.roots_mul (mul_ne_zero (nonzero t) nz),Multiset.filter_add,ih]
    by_cases h : keep t
    · rw [Multiset.filter_eq_self.mpr (fun z hz ↦ (pure t z hz).mpr h)]
      have hs : t ∉ J.filter keep := fun ht' ↦ ht (Finset.mem_filter.mp ht').1
      have ns := Finset.prod_ne_zero_iff.mpr (fun s (_ : s ∈ J.filter keep) ↦ nonzero s)
      simp only [Finset.filter_insert,h,ite_true,Finset.prod_insert hs,Polynomial.roots_mul (mul_ne_zero (nonzero t) ns)]
    · rw [Multiset.filter_eq_nil.mpr (fun z hz hs ↦ h ((pure t z hz).mp hs))]
      simp [Finset.filter_insert,h]

end DimensionGrowth
