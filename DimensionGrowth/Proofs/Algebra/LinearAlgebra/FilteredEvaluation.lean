/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.LocalMinors
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Lifting degree-filtered polynomial relations through successive powers of
the same ideal, on a fixed set of integral solution rows. -/

public noncomputable section
open MvPolynomial
open scoped BigOperators
namespace DimensionGrowth

/-- Lift only the nonzero coefficients, preserving the full support. -/
theorem liftPolynomial_support {R k : Type*} [CommRing R] [Field k] (red : R →+* k)
    (surj : Function.Surjective red) {n : ℕ} (f : Poly k n) :
    ∃ F : Poly R n, MvPolynomial.map red F = f ∧ F.support = f.support := by
  classical
  choose s hs using surj
  let F := ∑ d ∈ f.support, monomial d (s (f.coeff d))
  have hmap : MvPolynomial.map red F = f := by
    simp [F, map_monomial, hs]
  refine ⟨F, hmap, Finset.Subset.antisymm ?_ (hmap ▸ support_map_subset red F)⟩
  intro d hd
  by_contra hout
  have hzero : F.coeff d = 0 := by
    simp only [F, coeff_sum]
    exact Finset.sum_eq_zero fun a ha ↦ by
      simp [coeff_monomial, show a ≠ d from fun h ↦ hout (h ▸ ha)]
  exact mem_support_iff.mp hd hzero

theorem eval_support_sum {R : Type*} [CommRing R] {n : ℕ} (f : Poly R n) (z : Vec R n) :
    eval z f = ∑ d : f.support, f.coeff d * eval z (monomial d.val 1) := by
  classical
  rw [Finset.sum_coe_sort f.support (fun d ↦ f.coeff d * eval z (monomial d 1))]
  conv_lhs => rw [f.as_sum, map_sum]
  simp only [eval_monomial, one_mul]

/-- Suppose each first-order reduction of a polynomial of degree `D` leaves
an error polynomial of degree at most `D+Δ` with coefficients in `I`.
Iterating on its original monomial columns gives the claimed precision. -/
theorem liftEvaluationSpan {R ι : Type*} [CommRing R] {n : ℕ} (I : Ideal R)
    (x : ι → Vec R n) (W : Submodule R (ι → R)) (t Δ j : ℕ)
    (step : ∀ a < j, ∀ f : Poly R n, f.totalDegree ≤ t+a*Δ →
      ∃ v ∈ W, ∃ E : Poly R n, E.totalDegree ≤ t+(a+1)*Δ ∧
        (∀ d, E.coeff d ∈ I) ∧ ∀ i, eval (x i) f = v i + eval (x i) E)
    (f : Poly R n) (hf : f.totalDegree ≤ t) :
    ∃ v ∈ W, ∀ i, eval (x i) f - v i ∈ I^j := by
  classical
  induction j generalizing t f with
  | zero => exact ⟨0, W.zero_mem, by simp [Ideal.one_eq_top]⟩
  | succ j ih =>
    obtain ⟨v, hv, E, hdeg, hcoeff, heval⟩ := step 0 (Nat.zero_lt_succ _) f (by simpa using hf)
    have lift (d : E.support) : ∃ v ∈ W, ∀ i, eval (x i) (monomial d.val 1) - v i ∈ I^j := by
      apply ih (t := t+Δ)
      · intro a ha p hp
        convert step (a+1) (by omega) p (by nlinarith [hp]) using 1
        ring_nf
      · exact (totalDegree_monomial_le _ _).trans ((le_totalDegree d.property).trans (by simpa using hdeg))
    choose U hU hu using lift
    refine ⟨v + ∑ d : E.support, E.coeff d • U d,
      W.add_mem hv (W.sum_mem (fun d _ ↦ W.smul_mem _ (hU d))), fun i ↦ ?_⟩
    rw [heval, eval_support_sum, Pi.add_apply, Finset.sum_apply, pow_succ']
    have hm := (I*I^j).sum_mem (t := Finset.univ) fun (d : E.support) _ ↦
      Ideal.mul_mem_mul (hcoeff d.val) (hu d i)
    simpa only [mul_sub, Finset.sum_sub_distrib, Pi.smul_apply, smul_eq_mul,
      add_sub_add_left_eq_sub] using hm

/-- Use one finite set of column generators at a given precision for all
degree-bounded polynomials, then restrict to any original square minor. -/
theorem columnApproximation_of_evalSpan {R α : Type*} [CommRing R] [Fintype α] {n m : ℕ}
    (x : Fin m → Vec R n) (I : Ideal R) (j t : ℕ) (V : α → Fin m → R)
    (h : ∀ f : Poly R n, f.totalDegree ≤ t → ∃ v ∈ Submodule.span R (Set.range V),
      ∀ i, eval (x i) f - v i ∈ I^j) (d : Fin m → Fin n → ℕ) (hd : ∀ l, ∑ s, d l s ≤ t) :
    columnApproximation I (Matrix.of (fun i l ↦ ∏ s, x i s ^ d l s)) j (Fintype.card α) := by
  classical
  let E (l) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (d l)
  have he (l) : (E l).degree = ∑ s, d l s := by simp [E, Finsupp.degree_eq_sum]
  have hcol (l) : ∃ c : α → R, ∀ i, (∏ s, x i s ^ d l s) - ∑ b, c b * V b i ∈ I^j := by
    obtain ⟨v, hv, hval⟩ := h (monomial (E l) 1)
      ((totalDegree_monomial_le _ _).trans ((he l).le.trans (hd l)))
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hv
    refine ⟨c, fun i ↦ ?_⟩
    simpa [eval_monomial, Finsupp.prod_fintype (E l) _ (fun _ ↦ pow_zero _), E,
      Finset.sum_apply] using hval i
  choose c hc using hcol
  let η := Fintype.equivFin α
  refine ⟨Matrix.of (fun i b ↦ V (η.symm b) i), Matrix.of (fun b l ↦ c l (η.symm b)), fun i l ↦ ?_⟩
  simpa [Matrix.mul_apply, ← η.symm.sum_comp (fun b ↦ V b i * c l b), mul_comm] using hc l i

end DimensionGrowth
