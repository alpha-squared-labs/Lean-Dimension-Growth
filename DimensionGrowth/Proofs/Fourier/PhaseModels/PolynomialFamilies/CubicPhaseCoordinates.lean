/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic

/-! Coefficients and scalar-coordinate realization of an actual
one-variable cubic in the WEIL1 finite-field model. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Polynomial Classical
namespace DimensionGrowth

def cubicValue {R : Type*} [CommRing R] (a b c d x : R) : R := a*x^3+b*x^2+c*x+d

def cubicCharacterSum {k : Type*} [Field k] [Fintype k] (ψ : AddChar k ℂ) (a b c d : k) : ℂ :=
  ∑ x : k, ψ (cubicValue a b c d x)

variable {k : Type} [Field k]

private theorem lowerCubicTerms_degree (b c d : k) :
    ((C b*X 0^2+C c*X 0+C d) : Poly k 1).totalDegree ≤ 2 := by
  have quad := totalDegree_mul (C b : Poly k 1) (X 0^2)
  have lin := totalDegree_mul (C c : Poly k 1) (X 0)
  apply (totalDegree_add ..).trans (max_le ((totalDegree_add ..).trans (max_le ?_ ?_)) ?_)
  · simpa only [totalDegree_C,totalDegree_X_pow,zero_add] using quad
  · simp only [totalDegree_C,totalDegree_X,zero_add] at lin; omega
  · simp only [totalDegree_C]; decide

theorem cubicValue_polynomial_degree (a b c d : k) (na : a≠0) :
    (cubicValue (C a) (C b) (C c) (C d) (X 0 : Poly k 1)).totalDegree=3 := by
  have top : ((C a*X 0^3) : Poly k 1).totalDegree=3 := by
    rw [totalDegree_mul_of_isDomain (C_ne_zero.mpr na) (pow_ne_zero _ (X_ne_zero _)),
      totalDegree_C,totalDegree_X_pow,zero_add]
  rw [cubicValue,show (C a*X 0^3+C b*X 0^2+C c*X 0+C d : Poly k 1)=
    C a*X 0^3+(C b*X 0^2+C c*X 0+C d) by ring,totalDegree_add_eq_left_of_totalDegree_lt,top]
  rw [top]
  exact lt_of_le_of_lt (lowerCubicTerms_degree b c d) (by decide)

/-- A polynomial of total degree three in the original one-coordinate
model has a cubic scalar evaluation with nonzero top coefficient. -/
theorem univariateCubic_coefficients (F : Poly k 1) (degree : F.totalDegree=3) :
    ∃ a b c d : k, a ≠ 0 ∧ F = cubicValue (C a) (C b) (C c) (C d) (X 0) := by
  let e := uniqueAlgEquiv k (Fin 1)
  let G := e F
  have bound : G.natDegree ≤ 3 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    by_contra nz
    have coeff : G.coeff n = F.coeff (Finsupp.single 0 n) := coeff_uniqueAlgEquiv k F n
    rw [coeff] at nz
    have low := le_totalDegree (mem_support_iff.mpr nz)
    change (Finsupp.single (0 : Fin 1) n).degree ≤ F.totalDegree at low
    rw [Finsupp.degree_single,degree] at low
    omega
  have eC (x : k) : e (C x)=Polynomial.C x := e.commutes x
  have eX : e (X 0)=Polynomial.X := by simp [e,uniqueAlgEquiv_apply]
  have eq : F=cubicValue (C (G.coeff 3)) (C (G.coeff 2)) (C (G.coeff 1)) (C (G.coeff 0)) (X 0) := by
    apply e.injective
    change G = _
    rw [cubicValue,map_add,map_add,map_add,map_mul,map_mul,map_mul,map_pow,map_pow,eC,eC,eC,eC,eX]
    have exp := G.as_sum_range_C_mul_X_pow' (show G.natDegree < 4 by omega)
    apply exp.trans
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,mul_one]
    ring
  refine ⟨G.coeff 3,G.coeff 2,G.coeff 1,G.coeff 0,?_,eq⟩
  intro z
  rw [z,cubicValue,map_zero,zero_mul,zero_add] at eq
  have low := lowerCubicTerms_degree (G.coeff 2) (G.coeff 1) (G.coeff 0)
  rw [←eq,degree] at low
  omega

theorem cubicCharacterSum_rewrite [Fintype k] (ψ : AddChar k ℂ) (a b c d : k) :
    phaseSum ψ Set.univ (fun x : Vec k 1 ↦ eval x (cubicValue (C a) (C b) (C c) (C d) (X 0))) =
      cubicCharacterSum ψ a b c d := by
  simp only [phaseSum,Set.mem_univ,ite_true,cubicValue,map_add,map_mul,map_pow,eval_C,eval_X]
  exact Equiv.sum_comp (Equiv.funUnique (Fin 1) k) (fun x ↦ ψ (cubicValue a b c d x))

end DimensionGrowth
