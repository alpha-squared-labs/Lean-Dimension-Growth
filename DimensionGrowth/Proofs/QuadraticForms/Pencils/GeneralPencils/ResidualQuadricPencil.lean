/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Localization.FractionRing

/-! The exceptional parameters in a pencil of residual quadrics in the sevenfold count with large
Gauss image. A single maximal generic minor controls all radical vectors simultaneously. The
derivative is taken with the vector held fixed, including vectors on the base six-space of the
pencil. -/

public noncomputable section
open Matrix Polynomial
open scoped Polynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- Clearing the selected minor in a column-basis factorization over k(t)
gives an identity of polynomial matrices, including at rank zero. -/
theorem polynomialMatrix_minorFactorization (M : Matrix (Fin n) (Fin n) k[X]) :
    ∃ (r : ℕ) (rows cols : Fin r → Fin n), r ≤ n ∧ (M.submatrix rows cols).det ≠ 0 ∧
      M.submatrix id cols * (M.submatrix rows cols).adjugate * M.submatrix rows id =
        (M.submatrix rows cols).det • M := by
  classical
  let E := FractionRing k[X]
  let φ := algebraMap k[X] E
  let G := M.map φ
  obtain ⟨κ,c,hc,span,ind⟩ := exists_linearIndependent' E G.col
  let : Finite κ := Finite.of_injective c hc
  let : Fintype κ := Fintype.ofFinite κ
  let r := Fintype.card κ
  let order := (Fintype.equivFin κ).symm
  let cols := c ∘ order
  let C' := G.submatrix id cols
  obtain ⟨rows,nz⟩ := exists_row_minor C' (ind.comp order order.injective)
  let A := M.submatrix rows cols
  let A' := G.submatrix rows cols
  have representation (j : Fin n) : G.col j ∈ Submodule.span E (Set.range C'.col) := by
    change G.col j ∈ Submodule.span E (Set.range ((G.col ∘ c) ∘ order))
    rw [order.surjective.range_comp,span]
    exact Submodule.subset_span (Set.mem_range_self j)
  choose coord hcoord using fun j ↦ (Submodule.mem_span_range_iff_exists_fun E).mp (representation j)
  let T : Matrix (Fin r) (Fin n) E := Matrix.of fun i j ↦ coord j i
  have factor : C' * T = G := by
    ext i j
    simpa only [T,Matrix.of_apply,Matrix.mul_apply,Matrix.col,Matrix.transpose_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,mul_comm]
      using congrFun (hcoord j) i
  have rowFactor : A' * T = G.submatrix rows id := Matrix.ext fun i j ↦ congrArg (fun B ↦ B (rows i) j) factor
  have skeleton : C' * A'.adjugate * G.submatrix rows id = A'.det • G := by
    rw [← rowFactor,Matrix.mul_assoc,← Matrix.mul_assoc A'.adjugate A',Matrix.adjugate_mul,
      Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,factor]
  refine ⟨r,rows,cols,by simpa [r] using Fintype.card_le_of_injective c hc,?_,?_⟩
  · intro zero
    apply nz
    exact (φ.map_det A).symm.trans (zero ▸ map_zero φ)
  · apply Matrix.ext
    intro i j
    apply IsFractionRing.injective k[X] E
    change ((M.submatrix id cols * A.adjugate * M.submatrix rows id).map φ) i j =
      ((A.det • M).map φ) i j
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.map_smul' φ _ _ (map_mul φ)]
    change (C' * φ.mapMatrix A.adjugate * G.submatrix rows id) i j = (φ A.det • G) i j
    rw [φ.map_adjugate,φ.map_det]
    exact congrArg (fun B ↦ B i j) skeleton

private theorem minorDegree {r h : ℕ} (M : Matrix (Fin r) (Fin r) k[X])
    (bound : ∀ i j, (M i j).natDegree ≤ h) : M.det.natDegree ≤ r*h := by
  classical
  have sum (σ : Equiv.Perm (Fin r)) : ∑ i, (M (σ i) i).natDegree ≤ r*h := calc
    _ ≤ ∑ _i : Fin r, h := Finset.sum_le_sum fun i _ ↦ bound (σ i) i
    _ = r*h := by simp
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with sign | sign <;>
    simp only [sign,one_smul,Units.neg_smul,natDegree_neg] <;>
    exact (natDegree_prod_le _ _).trans (sum σ)

/-- Outside the roots of one polynomial of degree at most n*h, the derivative
of every pairing of a left and a right radical vector is zero. The vectors are
held constant when differentiating, and can be chosen after specialization. -/
theorem pencilRadical_derivative {h : ℕ} (M : Matrix (Fin n) (Fin n) k[X])
    (bound : ∀ i j, (M i j).natDegree ≤ h) : ∃ D : k[X], D ≠ 0 ∧ D.natDegree ≤ n*h ∧
      ∀ t : k, D.eval t ≠ 0 → ∀ v w : Vec k n,
        v ᵥ* M.map (evalRingHom t) = 0 → M.map (evalRingHom t) *ᵥ w = 0 →
        (((Polynomial.C ∘ v) ⬝ᵥ (M *ᵥ (Polynomial.C ∘ w))).derivative).eval t = 0 := by
  classical
  obtain ⟨r,rows,cols,hr,nz,factor⟩ := polynomialMatrix_minorFactorization M
  let A := M.submatrix rows cols
  let D := A.det
  refine ⟨D,nz,(minorDegree A (fun i j ↦ bound (rows i) (cols j))).trans (Nat.mul_le_mul_right h hr),?_⟩
  intro t hd v w left right
  let ev := evalRingHom t
  let V := Polynomial.C ∘ v
  let W := Polynomial.C ∘ w
  let a := V ᵥ* M.submatrix id cols
  let b := M.submatrix rows id *ᵥ W
  let u := A.adjugate *ᵥ b
  let q := V ⬝ᵥ (M *ᵥ W)
  change v ᵥ* M.map ev = 0 at left
  change M.map ev *ᵥ w = 0 at right
  have identity : a ⬝ᵥ u = D * q := by
    change V ᵥ* M.submatrix id cols ⬝ᵥ A.adjugate *ᵥ M.submatrix rows id *ᵥ W = D * q
    rw [← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,factor,
      Matrix.smul_mulVec,dotProduct_smul]
    rfl
  have evV : ev ∘ V = v := funext fun i ↦ eval_C
  have evW : ev ∘ W = w := funext fun i ↦ eval_C
  have az (i) : ev (a i) = 0 :=
    (ev.map_vecMul _ _ i).trans (evV ▸ congrFun left (cols i))
  have bz : ev ∘ b = 0 := funext fun i ↦ (ev.map_mulVec _ _ i).trans (evW ▸ congrFun right (rows i))
  have uz (i) : ev (u i) = 0 := by rw [show ev (u i) = _ from ev.map_mulVec A.adjugate b i,bz,Matrix.mulVec_zero]; rfl
  have qz : ev q = 0 := by
    change ev (∑ i, V i * (M *ᵥ W) i) = 0
    simp only [map_sum,map_mul,ev.map_mulVec,evW,right,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  have dz : ev (derivative (D*q)) = 0 := by
    rw [← identity]
    change ev (derivative (∑ i, a i * u i)) = 0
    simp only [map_sum,derivative_mul,map_add,map_mul,az,uz,zero_mul,mul_zero,
      add_zero,Finset.sum_const_zero]
  rw [derivative_mul,map_add,map_mul,map_mul,qz,mul_zero,zero_add] at dz
  exact (mul_eq_zero.mp dz).resolve_left hd

end DimensionGrowth
