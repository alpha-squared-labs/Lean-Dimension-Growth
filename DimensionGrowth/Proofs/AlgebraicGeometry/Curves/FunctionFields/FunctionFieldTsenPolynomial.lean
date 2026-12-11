/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.FunctionFields.FunctionFieldTsenZeros
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators

/-! A polynomial tuple of bounded degree is determined by its
coefficients. Evaluation at sufficiently many distinct constants turns
a system over the polynomial ring into fewer equations than unknowns
over the algebraically closed constant field. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Polynomial
namespace DimensionGrowth.FunctionFieldTsen
variable {k : Type*} [Field k] {σ : Type*}

/-- The polynomial tuples parameterized by vectors of coefficients. -/
def trial (m : ℕ) (c : σ × Fin (m+1) → k) (i : σ) : k[X] :=
  ∑ j : Fin (m+1), Polynomial.monomial j.val (c (i,j))

private theorem trial_degree (m : ℕ) (c : σ × Fin (m+1) → k) (i : σ) :
    (trial m c i).natDegree ≤ m :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ ↦
    (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt))

theorem trial_coeff (m : ℕ) (c : σ × Fin (m+1) → k) (i : σ) (j : Fin (m+1)) :
    (trial m c i).coeff j.val = c (i,j) := by
  classical
  simp [trial,Polynomial.coeff_monomial,Finsupp.single_apply,← Fin.ext_iff]

/-- Evaluation of the ith trial polynomial at a chosen constant as a
linear form in all trial coefficients. -/
def trialAt (m : ℕ) (a : k) (i : σ) : MvPolynomial (σ × Fin (m+1)) k :=
  ∑ j : Fin (m+1), X (i,j) * C (a^j.val)

private theorem eval_trialAt (m : ℕ) (a : k) (i : σ) (c : σ × Fin (m+1) → k) :
    eval c (trialAt m a i) = (trial m c i).eval a := by
  simp [trialAt,trial,Polynomial.eval_finsetSum,Polynomial.eval_monomial]

def testForm (F : MvPolynomial σ k[X]) (m : ℕ) (a : k) : MvPolynomial (σ × Fin (m+1)) k :=
  eval₂Hom (C.comp (Polynomial.evalRingHom a)) (trialAt m a) F

theorem eval_testForm (F : MvPolynomial σ k[X]) (m : ℕ) (a : k) (c : σ × Fin (m+1) → k) :
    eval c (testForm F m a) = (eval (trial m c) F).eval a := by
  have h : (eval c).comp (eval₂Hom (C.comp (Polynomial.evalRingHom a)) (trialAt m a)) =
      (Polynomial.evalRingHom a).comp (eval (trial m c)) := by
    apply ringHom_ext
    · intro r
      simp
    · intro i
      simpa using eval_trialAt m a i c
  exact RingHom.congr_fun h F

private theorem evaluation_degree (F : MvPolynomial σ k[X]) (x : σ → k[X]) (m D : ℕ)
    (bound : ∀ i, (x i).natDegree ≤ m) (coeff : ∀ u ∈ F.support, (F.coeff u).natDegree ≤ D) :
    (eval x F).natDegree ≤ D + F.totalDegree*m := by
  classical
  rw [eval_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro u hu
  refine (Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add (coeff u hu) ?_)
  calc
    _ ≤ ∑ i ∈ u.support, ((x i)^(u i)).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i ∈ u.support, u i * m := Finset.sum_le_sum (fun i _ ↦
      (Polynomial.natDegree_pow_le ..).trans (Nat.mul_le_mul_left _ (bound i)))
    _ = (∑ i ∈ u.support, u i) * m := (Finset.sum_mul ..).symm
    _ ≤ F.totalDegree*m := Nat.mul_le_mul_right m (le_totalDegree hu)

/-- Simultaneous polynomial equations over k[t] of degree at most d in
the unknowns. The tuple obtained has a nonzero polynomial coordinate.
No homogeneity assumption is necessary if the origin is a solution. -/
theorem polynomial_system [Fintype σ] [IsAlgClosed k] {ι : Type*} [Fintype ι] (F : ι → MvPolynomial σ k[X]) (d : ℕ)
    (degree : ∀ i, (F i).totalDegree ≤ d) (origin : ∀ i, eval (0 : σ → k[X]) (F i) = 0)
    (width : Fintype.card ι * d < Fintype.card σ) :
    ∃ x : σ → k[X], x ≠ 0 ∧ ∀ i, eval x (F i) = 0 := by
  classical
  let D := Finset.univ.sup (fun i ↦ (F i).support.sup (fun u ↦ ((F i).coeff u).natDegree))
  let m := Fintype.card ι * (D+1)
  let L := D + d*m + 1
  let a (t : Fin L) : k := Infinite.natEmbedding k t.val
  have inj : Function.Injective a := (Infinite.natEmbedding k).injective.comp Fin.val_injective
  let forms (j : ι × Fin L) := testForm (F j.1) m (a j.2)
  have zero : ∀ j, eval (0 : σ × Fin (m+1) → k) (forms j) = 0 := by
    intro j
    have eq : trial m (0 : σ × Fin (m+1) → k) = 0 := funext (fun i ↦ by simp [trial])
    change eval _ (testForm (F j.1) m (a j.2)) = 0
    rw [eval_testForm,eq,origin,Polynomial.eval_zero]
  have size : Fintype.card (ι × Fin L) < Fintype.card (σ × Fin (m+1)) := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    calc
      Fintype.card ι * L = (Fintype.card ι * d+1)*m := by dsimp [L,m]; ring
      _ ≤ Fintype.card σ * m := Nat.mul_le_mul_right m width
      _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self m) (Nat.zero_lt_of_lt width)
  obtain ⟨c,nc,sol⟩ := exists_nonzero_common_zero forms zero size
  refine ⟨trial m c,?_,fun i ↦ Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj ?_ ?_⟩
  · intro eq
    apply nc
    funext t
    exact (trial_coeff m c t.1 t.2).symm.trans (congrArg (fun q : k[X] ↦ q.coeff t.2.val) (congrFun eq t.1))
  · intro j
    exact (eval_testForm (F i) m (a j) c).symm.trans (sol (i,j))
  · rw [Fintype.card_fin]
    apply Nat.lt_succ_of_le
    apply (evaluation_degree _ _ m D (trial_degree m c) _).trans
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right m (degree i)) D
    · intro u hu
      exact (Finset.le_sup (f := fun u ↦ ((F i).coeff u).natDegree) hu).trans
        (Finset.le_sup (f := fun v ↦ (F v).support.sup (fun u ↦ ((F v).coeff u).natDegree)) (Finset.mem_univ i))

end DimensionGrowth.FunctionFieldTsen
