/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.Grid
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-! Eliminate one original coordinate in a rectangular box. Its leading
coefficient and resultant control all exceptional parameter values. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

theorem isRelPrime_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {f g : R} (h : IsRelPrime f g) : IsRelPrime (e f) (e g) := by
  intro c hf hg
  have a : e.symm c ∣ f := by simpa using map_dvd e.symm hf
  have b : e.symm c ∣ g := by simpa using map_dvd e.symm hg
  exact (MulEquiv.isUnit_map e.symm).mp (h a b)

/-- Coprime polynomials over a factorial parameter ring have nonzero
resultant. In the Sylvester kernel, f divides a polynomial of degree
strictly smaller than its own. -/
theorem resultant_ne_zero_of_relPrime {R : Type*} [CommRing R] [IsDomain R]
    [DecompositionMonoid (Polynomial R)] {f g : Polynomial R} (nf : f ≠ 0)
    (rel : IsRelPrime f g) : f.resultant g ≠ 0 := by
  classical
  let S := Polynomial.sylvesterMap f g le_rfl le_rfl
  have ker : LinearMap.ker S = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨p,q⟩ zero
    have eq : f * (q : Polynomial R) + g * (p : Polynomial R) = 0 :=
      congrArg Subtype.val zero
    have divides : f ∣ (p : Polynomial R) := rel.dvd_of_dvd_mul_left
      (show f ∣ g * (p : Polynomial R) by
        rw [show g * (p : Polynomial R) = -(f * (q : Polynomial R)) by linear_combination eq]
        exact dvd_neg.mpr (dvd_mul_right ..))
    have pzero : (p : Polynomial R) = 0 := by
      by_contra nz
      have lt := Polynomial.mem_degreeLT.mp p.property
      rw [← Polynomial.degree_eq_natDegree nf] at lt
      exact lt.not_ge (Polynomial.degree_le_of_dvd divides nz)
    have qzero : (q : Polynomial R) = 0 := by simpa [pzero, nf] using eq
    exact Prod.ext (Subtype.ext pzero) (Subtype.ext qzero)
  let b := ((Polynomial.degreeLT.basis R f.natDegree).prod (Polynomial.degreeLT.basis R g.natDegree)).reindex finSumFinEquiv
  let c := Polynomial.degreeLT.basis R (f.natDegree + g.natDegree)
  have ind := (b.linearIndependent.map' S ker).map' c.equivFun.toLinearMap c.equivFun.ker
  change (f.sylvester g f.natDegree g.natDegree).det ≠ 0
  rw [← Polynomial.toMatrix_sylvesterMap' f g le_rfl le_rfl]
  apply Matrix.nonsingular_iff_det_ne_zero.mp
  apply Matrix.linearIndependent_col_iff.mp
  change LinearIndependent R (S.toMatrix b c).col
  have col : (S.toMatrix b c).col = c.equivFun.toLinearMap ∘ S ∘ b := by
    funext j i
    simp [Matrix.col,LinearMap.toMatrix_apply,Basis.equivFun_apply]
  rwa [col]

private theorem determinant_totalDegree {k : Type*} [CommRing k] {n m d : ℕ}
    (M : Matrix (Fin m) (Fin m) (Poly k n)) (size : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ m*d := by
  classical
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  have prod := (totalDegree_finsetProd Finset.univ (fun i ↦ M (σ i) i)).trans
    (Finset.sum_le_sum fun i _ ↦ size (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with pos | neg
  · simpa [pos] using prod
  · simpa [neg] using prod

/-- For positive degree in the first variable, outside the zero set of
one polynomial of bounded degree, specialization preserves the positive
degree of the denominator and its coprimality with the numerator. -/
theorem divisibilityFibre_certificate {k : Type} [Field k] {n d : ℕ} (q g : Poly k (n+1))
    (dq : q.totalDegree ≤ d) (dg : g.totalDegree ≤ d) (varies : 0 < q.degreeOf 0) (rel : IsRelPrime q g) :
    let Q := finSuccEquiv k n q
    let G := finSuccEquiv k n g
    ∃ E : Poly k n, E ≠ 0 ∧ E.totalDegree ≤ (2*d+1)*d ∧ ∀ y : Vec k n, eval y E ≠ 0 →
      (Q.map (eval y)).natDegree = Q.natDegree ∧
      (Q.map (eval y)).resultant (G.map (eval y)) Q.natDegree G.natDegree ≠ 0 := by
  classical
  intro Q G
  have nq : Q ≠ 0 := by
    intro z
    have h := natDegree_finSuccEquiv q
    change Q.natDegree = q.degreeOf 0 at h
    simp [z] at h
    omega
  have r := resultant_ne_zero_of_relPrime nq (isRelPrime_equiv (finSuccEquiv k n).toRingEquiv rel)
  have qdeg : Q.natDegree ≤ d := by simpa only [Q,natDegree_finSuccEquiv] using (degreeOf_le_totalDegree q 0).trans dq
  have gdeg : G.natDegree ≤ d := by simpa only [G,natDegree_finSuccEquiv] using (degreeOf_le_totalDegree g 0).trans dg
  have coef (p : Poly k (n+1)) (hp : p.totalDegree ≤ d) (j : ℕ) :
      (((finSuccEquiv k n p).coeff j).totalDegree) ≤ d := by
    by_cases z : (finSuccEquiv k n p).coeff j = 0
    · simp [z]
    · exact (Nat.le_add_right ..).trans ((totalDegree_coeff_finSuccEquiv_add_le p j z).trans hp)
  have size : (Q.resultant G).totalDegree ≤ (Q.natDegree+G.natDegree)*d := by
    apply determinant_totalDegree
    intro i j
    cases j using Fin.addCases with
    | left j => simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]; split
                · exact coef g dg _
                · simp
    | right j => simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]; split
                 · exact coef q dq _
                 · simp
  refine ⟨Q.leadingCoeff * Q.resultant G, mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr nq) r, ?_, ?_⟩
  · have maxSize := Nat.mul_le_mul_right d (show Q.natDegree+G.natDegree ≤ 2*d by omega)
    calc
      _ ≤ Q.leadingCoeff.totalDegree + (Q.resultant G).totalDegree := totalDegree_mul ..
      _ ≤ d + 2*d*d := Nat.add_le_add (coef q dq Q.natDegree) (size.trans maxSize)
      _ = _ := by ring
  · intro y good
    rw [map_mul] at good
    exact ⟨Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (left_ne_zero_of_mul good),
      by rw [Polynomial.resultant_map_map]; exact right_ne_zero_of_mul good⟩

end DimensionGrowth
