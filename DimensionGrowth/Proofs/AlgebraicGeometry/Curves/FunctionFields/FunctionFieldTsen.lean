/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.FunctionFields.FunctionFieldTsenPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.MvPolynomial.Localization

/-! Tsen's theorem for the rational function field of an algebraically
closed field. Clearing the scalar denominators keeps the degree in the
unknowns and gives integral equations for polynomial interpolation. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Polynomial nonZeroDivisors
namespace DimensionGrowth.FunctionFieldTsen
variable {k : Type*} [Field k] {σ : Type*} [Fintype σ]
local notation "j" => algebraMap k[X] (RatFunc k)

omit [Fintype σ] in
private theorem clearDenominator (F : MvPolynomial σ (RatFunc k)) :
    ∃ (G : MvPolynomial σ k[X]) (b : RatFunc k), b ≠ 0 ∧ map j G = F*C b := by
  let := MvPolynomial.algebraMvPolynomial (σ := σ) (R := k[X]) (S := RatFunc k)
  let S := (nonZeroDivisors k[X]).map (C (σ := σ))
  obtain ⟨⟨G,v⟩,h⟩ := IsLocalization.surj S F
  obtain ⟨t,ht,e⟩ := v.property
  have nz : j t ≠ 0 := fun eq ↦ (mem_nonZeroDivisors_iff_ne_zero.mp ht) ((IsFractionRing.injective k[X] (RatFunc k)) (eq.trans (map_zero j).symm))
  refine ⟨G,j t,nz,?_⟩
  change F * map j v.val = map j G at h
  rw [← e,map_C] at h
  exact h.symm

/-- An affine system with a specified zero at the origin, uniformly
bounded degree d, and more than rd variables has a nonzero solution
in k(t); r is the number of equations. -/
theorem rational_system [IsAlgClosed k] {ι : Type*} [Fintype ι] (F : ι → MvPolynomial σ (RatFunc k))
    (d : ℕ) (degree : ∀ i, (F i).totalDegree ≤ d)
    (origin : ∀ i, eval (0 : σ → RatFunc k) (F i) = 0)
    (width : Fintype.card ι * d < Fintype.card σ) :
    ∃ x : σ → RatFunc k, x ≠ 0 ∧ ∀ i, eval x (F i) = 0 := by
  classical
  have emb := IsFractionRing.injective k[X] (RatFunc k)
  choose G b bn eq using fun i ↦ clearDenominator (F i)
  have degrees (i) : (G i).totalDegree ≤ d := by
    have h : (map j (G i)).totalDegree = (G i).totalDegree := by
      simp only [totalDegree,support_map_of_injective _ emb]
    rw [← h,eq]
    exact (totalDegree_mul ..).trans (by simpa using degree i)
  have ev (x : σ → k[X]) (i : ι) : j (eval x (G i)) = eval (j ∘ x) (F i) * b i := by
    rw [eval₂_comp,← eval_map,eq,map_mul,eval_C]
  have origins (i) : eval (0 : σ → k[X]) (G i) = 0 := by
    apply emb
    have z : j ∘ (0 : σ → k[X]) = 0 := funext fun _ ↦ map_zero _
    rw [ev,z,origin,zero_mul,map_zero]
  obtain ⟨x,nx,sol⟩ := polynomial_system G d degrees origins width
  refine ⟨j ∘ x,fun eqz ↦ nx (funext fun i ↦ emb ((congrFun eqz i).trans (map_zero j).symm)),fun i ↦ ?_⟩
  exact (mul_eq_zero.mp ((ev x i).symm.trans ((congrArg j (sol i)).trans (map_zero _)))).resolve_right (bn i)

/-- Every homogeneous form of positive degree d in more than d
variables over k(t) has a nontrivial zero. -/
theorem ratFunc_C1 [IsAlgClosed k] (F : MvPolynomial σ (RatFunc k)) {d : ℕ}
    (hom : F.IsHomogeneous d) (positive : 0 < d) (width : d < Fintype.card σ) :
    ∃ x : σ → RatFunc k, x ≠ 0 ∧ eval x F = 0 := by
  have z : eval 0 F = 0 := by
    rw [eval_zero]
    exact hom.coeff_eq_zero (by simpa using positive.ne)
  obtain ⟨x,nx,zero⟩ := rational_system (fun _ : Unit ↦ F) d (fun _ ↦ hom.totalDegree_le)
    (fun _ ↦ z) (by simpa using width)
  exact ⟨x,nx,zero ()⟩

end DimensionGrowth.FunctionFieldTsen
