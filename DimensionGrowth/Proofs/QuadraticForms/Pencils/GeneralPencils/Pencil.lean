/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Analytic
import TauCeti.Algebra.MvPolynomial.Degrees

/-! The graph of the six-variable pencil and homogeneous coefficients of a
constant completed-square phase. -/

public noncomputable section
open scoped BigOperators
open MvPolynomial

namespace DimensionGrowth.Pencil

variable {k : Type*} [Field k] {m : ℕ}

private theorem entry_degree (P : Pencil k m) (i j : Fin m) :
    ((pencilPolynomial P) i j).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  apply max_le <;> exact (totalDegree_mul _ _).trans (by simp)

private theorem eval_matrix (P : Pencil k m) (t : Vec k 2) :
    (eval t).mapMatrix (pencilPolynomial P) = P.matrix t := by
  ext i j
  simp [RingHom.mapMatrix_apply, pencilPolynomial, Pencil.matrix, smul_eq_mul]

private theorem eval_numerator (P : Pencil k m) (v : Vec k m) (l t : Vec k 2) :
    eval t (pencilNumerator P v l) =
      (eval t P.C + dot l t) * (P.matrix t).det -
      (4 : k)⁻¹ * quad (P.matrix t).adjugate (fun i ↦ eval t (P.b i) + v i) := by
  let b := fun i ↦ P.b i + MvPolynomial.C (v i)
  change eval t ((P.C + linForm l) * (pencilPolynomial P).det -
    MvPolynomial.C (4 : k)⁻¹ * dotProduct b ((pencilPolynomial P).adjugate.mulVec b)) = _
  have hlin : eval t (linForm l) = dot l t := by simp [linForm, dot]
  rw [map_sub, map_mul, map_add, hlin, RingHom.map_det, eval_matrix, map_mul, eval_C,
    RingHom.map_dotProduct]
  simp only [Function.comp_def, RingHom.map_mulVec, b, map_add, eval_C]
  rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, eval_matrix]
  rfl

private theorem det_mul_phase (P : Pencil k m) (v : Vec k m) (l t : Vec k 2)
    (ht : (P.matrix t).det ≠ 0) :
    (P.matrix t).det * pencilPhase P v l t = eval t (pencilNumerator P v l) := by
  let b := fun i ↦ eval t (P.b i) + v i
  rw [eval_numerator, pencilPhase]
  change (P.matrix t).det * (eval t P.C + dot l t - (4 : k)⁻¹ * quad (P.matrix t)⁻¹ b) = _
  have hinv : quad (P.matrix t)⁻¹ b = (P.matrix t).det⁻¹ * quad (P.matrix t).adjugate b := by
    change dotProduct b ((P.matrix t)⁻¹.mulVec b) = _ * dotProduct b _
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hinv]
  field_simp [ht]
  ring

/-- Determinants and cofactors bound the degrees of the denominator and numerator.
The inverse matrix identity gives the graph after restricting to the determinant open. -/
theorem graphDegrees : Claim.pencilGraphDegrees := by
  intro k _ P v l
  let M := pencilPolynomial P
  let b := fun i ↦ P.b i + MvPolynomial.C (v i)
  have hD : M.det.totalDegree ≤ 6 := by
    simpa using totalDegree_det_le (entry_degree P)
  have hAdj (i j : Fin 6) : (M.adjugate i j).totalDegree ≤ 5 := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    apply (totalDegree_mul _ _).trans
    have hsign : ((-1 : Poly k 2) ^ (j.val + i.val)).totalDegree = 0 := by
      simpa using totalDegree_C (σ := Fin 2) ((-1 : k) ^ (j.val + i.val))
    rw [hsign, zero_add]
    simpa using totalDegree_det_le (M := M.submatrix j.succAbove i.succAbove)
      (fun a c ↦ entry_degree P (j.succAbove a) (i.succAbove c))
  have hb (i : Fin 6) : (b i).totalDegree ≤ 2 :=
    (totalDegree_add _ _).trans (max_le (P.bquad i).totalDegree_le (by simp))
  have hlin : (linForm l).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by simp)
  have hAb (i : Fin 6) : (M.adjugate.mulVec b i).totalDegree ≤ 7 := by
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (hAdj i j) (hb j))
  refine ⟨hD, hAdj, ?_, ?_⟩
  · apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans (Nat.add_le_add
        ((totalDegree_add _ _).trans (max_le P.cubic.totalDegree_le (hlin.trans (by decide)))) hD)
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, zero_add]
      refine totalDegree_finsetSum_le fun i _ ↦ ?_
      exact (totalDegree_mul _ _).trans (Nat.add_le_add (hb i) (hAb i))
  · intro t
    rw [RingHom.map_det, eval_matrix]
    intro ht z
    rw [← det_mul_phase P v l t ht]
    exact (mul_right_inj' ht).symm

open scoped Matrix

theorem quad_expand (A : Mat k m) (hA : A.IsSymm) (b v : Vec k m) (s : k) :
    quad A (s • b + v) = s^2 * quad A b + 2*s*dot b (A.mulVec v) + quad A v := by
  change (s • b + v) ⬝ᵥ A.mulVec (s • b + v) =
    s^2 * (b ⬝ᵥ A.mulVec b) + 2*s*(b ⬝ᵥ A.mulVec v) + v ⬝ᵥ A.mulVec v
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [hA.dotProduct_mulVec_comm (x := v) (y := b)]
  ring

private theorem matrix_smul (P : Pencil k m) (u : k) (t : Vec k 2) :
    P.matrix (u • t) = u • P.matrix t := by
  simp [Pencil.matrix, smul_add, smul_smul]

private theorem quad_smul_matrix (A : Mat k m) (b : Vec k m) (u : k) :
    quad (u • A) b = u * quad A b := by
  change dotProduct b ((u • A).mulVec b) = u * dotProduct b (A.mulVec b)
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- On a nonzero ray, multiply the constant phase equation by 4u. Its
quartic polynomial in u vanishes on the punctured field. The constant and
quadratic coefficients give the two necessary identities in `Claim.pencilHomogeneousParts`. -/
theorem homogeneousParts : Claim.pencilHomogeneousParts := by
  intro k _ _ m P v l hchar hconst t ht
  obtain ⟨c, hc⟩ := hconst
  let A := (P.matrix t)⁻¹
  let b : Vec k m := fun i ↦ eval t (P.b i)
  have hA : A.IsSymm := ((P.sym₀.smul (t 0)).add (P.sym₁.smul (t 1))).inv
  have h2 := Ring.two_ne_zero hchar
  have h4 : (4:k) ≠ 0 := by simpa [show (2:k)*2 = 4 by ring] using mul_ne_zero h2 h2
  let a₄ := 4*eval t P.C - quad A b
  let a₂ := 4*dot l t - 2*dot b (A.mulVec v)
  let f : Polynomial k := Polynomial.C a₄ * Polynomial.X^4 + Polynomial.C a₂ * Polynomial.X^2 -
    Polynomial.C (4*c) * Polynomial.X - Polynomial.C (quad A v)
  have root (u : k) (hu : u ≠ 0) : f.IsRoot u := by
    let := invertibleOfNonzero hu
    have hdet : (P.matrix (u • t)).det ≠ 0 := by
      rw [matrix_smul, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hu) ht
    have hbt : (fun i ↦ eval (u • t) (P.b i) + v i) = u^2 • b + v := by
      funext i
      simp [b, (P.bquad i).eval_smul]
    have hdot : dot l (u • t) = u * dot l t := dotProduct_smul ..
    have he := hc (u • t) hdet
    rw [pencilPhase, hbt, P.cubic.eval_smul, hdot, matrix_smul,
      Matrix.inv_smul _ u (isUnit_iff_ne_zero.mpr ht), invOf_eq_inv] at he
    change u^3 * eval t P.C + u * dot l t - (4:k)⁻¹ * quad (u⁻¹ • A) (u^2 • b + v) = c at he
    rw [quad_smul_matrix, quad_expand _ hA] at he
    change f.eval u = 0
    simp only [f, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, a₄, a₂]
    field_simp [hu, h4] at he
    linear_combination he
  have hf : f = 0 := f.eq_zero_of_infinite_isRoot <|
    (Set.finite_singleton (0:k)).infinite_compl.mono (fun u hu ↦ root u hu)
  have hz := congrArg (fun p : Polynomial k ↦ p.coeff 0) hf
  have ht₂ := congrArg (fun p : Polynomial k ↦ p.coeff 2) hf
  simp [f] at hz ht₂
  refine ⟨hz, ?_⟩
  change 2*dot l t = dot b (A.mulVec v)
  apply (mul_right_inj' h2).mp
  linear_combination ht₂

end DimensionGrowth.Pencil
