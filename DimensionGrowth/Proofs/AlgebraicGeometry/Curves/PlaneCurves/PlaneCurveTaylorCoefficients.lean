/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Geometry
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic
import Mathlib.Tactic

/-! Taylor coefficients with their original coefficient degrees. The
coefficient identity follows the monomial induction of TauCeti's
`MvPolynomial.coeff_taylor_X_map_C` (Apache 2.0); only the compatible
Hasse derivative module is needed. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type*} [Field k]

/-- Translate a plane polynomial at its generic point, retaining the two
increments as separate variables. -/
def planeTaylorPolynomial : Poly k 2 →ₐ[k] Poly (Poly k 2) 2 :=
  aeval fun i ↦ (X i : Poly (Poly k 2) 2) + C (X i)

theorem planeTaylorPolynomial_coeff (F : Poly k 2) (d : Fin 2 →₀ ℕ) :
    (planeTaylorPolynomial F).coeff d = hasseDeriv d F := by
  induction F using MvPolynomial.induction_on generalizing d with
  | C a =>
    rw [show planeTaylorPolynomial (C a : Poly k 2) = C (C a) by simp [planeTaylorPolynomial,algebraMap_eq]]
    by_cases hd : d=0
    · subst d; simp
    · rw [coeff_C,ite_eq_right (Ne.symm hd),hasseDeriv_C hd]
  | add f g hf hg => simp [hf,hg]
  | mul_X f i ih =>
    rw [map_mul,show planeTaylorPolynomial (X i : Poly k 2)=X i+C (X i) from aeval_X ..,
      hasseDeriv_mul_X,mul_comm (hasseDeriv d f)]
    simp [mul_add,mul_comm _ (C _),coeff_C_mul,coeff_mul_X',ih]

theorem planeTaylorPolynomial_coeffDegree (F : Poly k 2) (d : Fin 2 →₀ ℕ) :
    ((planeTaylorPolynomial F).coeff d).totalDegree ≤ F.totalDegree := by
  rw [planeTaylorPolynomial_coeff]
  apply Finset.sup_le
  intro m hm
  have nonzero := mem_support_iff.mp hm
  rw [hasseDeriv_coeff] at nonzero
  have h := le_totalDegree (mem_support_iff.mpr (right_ne_zero_of_mul nonzero))
  rw [Finsupp.sum_fintype] at h ⊢ <;> simp
  simp only [Finsupp.add_apply,Finset.sum_add_distrib,Fin.sum_univ_two] at h
  omega

theorem planeTaylorPolynomial_constant (F : Poly k 2) : (planeTaylorPolynomial F).coeff 0 = F := by
  rw [planeTaylorPolynomial_coeff]
  simp

theorem planeTaylorPolynomial_linear (F : Poly k 2) (i : Fin 2) :
    (planeTaylorPolynomial F).coeff (Finsupp.single i 1) = pderiv i F := by
  rw [planeTaylorPolynomial_coeff]
  simpa using factorial_smul_hasseDeriv_single i 1 F

/-- Evaluation of the Taylor polynomial is translation in any target algebra. -/
theorem planeTaylorPolynomial_eval {B : Type*} [CommRing B] [Algebra k B]
    (F : Poly k 2) (φ : Poly k 2 →ₐ[k] B) (u : Vec B 2) :
    aeval (fun i ↦ φ (X i) + u i) F =
      ∑ e ∈ (planeTaylorPolynomial F).support,
        φ ((planeTaylorPolynomial F).coeff e) * u 0^(e 0) * u 1^(e 1) := by
  have sub (P : Poly k 2) : aeval (fun i ↦ φ (X i)+u i) P =
      eval₂Hom (φ : Poly k 2 →+* B) u (planeTaylorPolynomial P) := by
    induction P using MvPolynomial.induction_on with
    | C a => simp [planeTaylorPolynomial,algebraMap_eq]
    | add P Q ih jh => simp only [map_add,ih,jh]
    | mul_X P i ih =>
      rw [map_mul,map_mul,map_mul,ih,aeval_X,show planeTaylorPolynomial (X i : Poly k 2) = X i+C (X i) from aeval_X ..,
        map_add,eval₂Hom_X',eval₂Hom_C,add_comm (φ (X i))]
      rfl
  rw [sub,show eval₂Hom (φ : Poly k 2 →+* B) u (planeTaylorPolynomial F) =
    eval₂ (φ : Poly k 2 →+* B) u (planeTaylorPolynomial F) from rfl,eval₂_eq']
  apply Finset.sum_congr rfl
  intro e _
  rw [Fin.prod_univ_two]
  exact (mul_assoc (φ _) _ _).symm

end DimensionGrowth
