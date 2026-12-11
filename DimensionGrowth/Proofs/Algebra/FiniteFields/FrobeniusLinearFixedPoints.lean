/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic

/-! Cardinality of a Frobenius-linear system over a field of
characteristic two. In a basis of its span made of solutions, every
solution has coefficients fixed by squaring. -/

public noncomputable section
open Module Submodule Finset
open scoped Classical
namespace DimensionGrowth

theorem charTwo_frobeniusSystem_card {k : Type} [Field k] [Fintype k] [CharP k 2]
    {n : ℕ} (L : (Fin n → k) →ₗ[k] (Fin n → k)) (S : Finset (Fin n → k))
    (fixed : ∀ x∈S, ∀ j,(x j)^2=L x j) : S.card≤2^n := by
  let d := finrank k (span k (S:Set (Fin n → k)))
  obtain ⟨v,on,sp,ind⟩ := Submodule.exists_fun_fin_finrank_span_eq k (S:Set (Fin n → k))
  have rep (x : S) : ∃ a : Fin d → k, ∑ i,a i • v i=x.val := by
    apply (Submodule.mem_span_range_iff_exists_fun k).mp
    rw [sp]
    exact Submodule.subset_span x.property
  choose coeff sum using rep
  let φ := frobeniusEquiv k 2
  have undo (u : k) : (φ.symm u)^2=u := frobeniusEquiv_symm_pow_p ..
  have bits (x : S) (i : Fin d) : coeff x i=0 ∨ coeff x i=1 := by
    have image : (∑ i,coeff x i • L (v i))=L x.val := by
      simpa only [map_sum,map_smul] using congrArg L (sum x)
    have row (a : Fin d) (j : Fin n) := fixed (v a) (on a) j
    have root : (∑ i,φ.symm (coeff x i) • v i)=x.val := by
      funext j
      apply φ.injective
      change (∑ i,φ.symm (coeff x i) • v i) j ^ 2=x.val j ^ 2
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_pow_char,mul_pow,
        undo,fixed _ x.property]
      have h := congrFun image j
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,←row] using h
    have same := (Fintype.linearIndependent_iffₛ.mp ind _ _ (root.trans (sum x).symm)) i
    have sq : (coeff x i)^2=coeff x i :=
      (congrArg (·^2) same.symm).trans (frobeniusEquiv_symm_pow_p ..)
    exact (mul_eq_zero.mp (show coeff x i*(coeff x i-1)=0 by linear_combination sq)).imp id sub_eq_zero.mp
  let test (x : S) (i : Fin d) : Bool := decide (coeff x i=1)
  have inj : Function.Injective test := by
    intro x y eq
    have same (i : Fin d) : coeff x i=coeff y i := by
      have h := congrFun eq i
      rcases bits x i with hx|hx <;> rcases bits y i with hy|hy <;> simp_all [test]
    exact Subtype.ext ((sum x).symm.trans ((Finset.sum_congr rfl (fun i _ ↦ congrArg (· • v i) (same i))).trans (sum y)))
  have le : d≤n := by simpa only [Fintype.card_fin,finrank_fin_fun] using ind.fintype_card_le_finrank
  have count := Fintype.card_le_of_injective test inj
  exact (show S.card≤2^d by simpa [Fintype.card_fun] using count).trans (Nat.pow_le_pow_right (by decide) le)

/-- The fourth powers of two variables are prescribed by an invertible
two-by-two system of linear forms in the variables and their squares.
There are at most sixteen solutions. -/
theorem charTwo_binaryFourthSystem_card {k : Type} [Field k] [Fintype k] [CharP k 2]
    (a b c d : k) (unit : a*d-b*c≠0) (P Q : (Fin 4 → k) →ₗ[k] k)
    (S : Finset (Fin 2 → k))
    (eq : ∀ t∈S, let z := ![t 0,t 1,(t 0)^2,(t 1)^2]
      a*(t 0)^4+b*(t 1)^4=P z ∧ c*(t 0)^4+d*(t 1)^4=Q z) : S.card≤16 := by
  let j (t : Fin 2 → k) : Fin 4 → k := ![t 0,t 1,(t 0)^2,(t 1)^2]
  let δ := a*d-b*c
  let V (i : Fin 4) : (Fin 4 → k) →ₗ[k] k := LinearMap.proj i
  let M : (Fin 4 → k) →ₗ[k] (Fin 4 → k) := LinearMap.pi
    ![V 2,V 3,δ⁻¹ • (d • P-b • Q),δ⁻¹ • (a • Q-c • P)]
  have fixed (z) (hz : z∈S.image j) (i : Fin 4) : z i^2=M z i := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨h,g⟩ := eq t ht
    change a*(t 0)^4+b*(t 1)^4=P (j t) at h
    change c*(t 0)^4+d*(t 1)^4=Q (j t) at g
    fin_cases i
    · rfl
    · rfl
    · change ((t 0)^2)^2=δ⁻¹*(d*P (j t)-b*Q (j t))
      rw [←h,←g]
      dsimp only [δ]
      field_simp
      ring
    · change ((t 1)^2)^2=δ⁻¹*(a*Q (j t)-c*P (j t))
      rw [←h,←g]
      dsimp only [δ]
      field_simp
      ring
  have inj : Function.Injective j := by
    intro x y h
    funext i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
  simpa only [card_image_of_injective _ inj,show 2^4=16 by decide] using charTwo_frobeniusSystem_card M (S.image j) fixed

end DimensionGrowth
