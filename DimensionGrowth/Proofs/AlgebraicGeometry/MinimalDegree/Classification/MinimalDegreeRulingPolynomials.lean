/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeRulingLift
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots

/-! The inverse on the finite rulings has polynomial coefficients in the
base parameter. A block of degree a contributes degree at most a+1. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.ScrollBlocks
variable {k : Type} [Field k] {r n : ℕ}
    {a : Fin r → ℕ} {L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k)}
    {S : Set (Vec k (n+1))}

private theorem ruling_single (t : k) (i : Fin r) :
    rulingMap a L (some t) (Pi.single i 1)=
      ∑ j : Fin (a i+1),t^j.val • L.symm (Pi.single i (Pi.single j 1)) := by
  apply L.injective
  ext h b
  rw [rulingMap_finite,map_sum]
  simp only [map_smul,LinearEquiv.apply_symm_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  by_cases eq : h=i
  · subst h
    simp [Pi.single_apply]
  simp [eq]

namespace RulingProjection
variable (D : RulingProjection S a L)

private theorem polarPolynomial (q : coneQuadrics S) (i h : Fin r) :
    ∃ F : Polynomial k,F.natDegree≤a i+a h ∧ ∀ t,F.eval t=
      (quadricHessian k (n+1) q.val *ᵥ D.R (rulingMap a L (some t) (Pi.single h 1))) ⬝ᵥ
        D.R (rulingMap a L (some t) (Pi.single i 1)) := by
  classical
  let v (i : Fin r) (j : Fin (a i+1)) := D.R (L.symm (Pi.single i (Pi.single j 1)))
  let Q := (quadricHessian k (n+1) q.val).toBilin'
  let term (j : Fin (a i+1)) (z : Fin (a h+1)) :=
    Polynomial.C (Q (v i j) (v h z))*Polynomial.X^(j.val+z.val)
  refine ⟨∑ j,∑ z,term j z,Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ ↦
    Polynomial.natDegree_sum_le_of_forall_le _ _ (fun z _ ↦ ?_)),fun t ↦ ?_⟩
  · have b : (term j z).natDegree≤(Polynomial.C (Q (v i j) (v h z))).natDegree+((Polynomial.X : Polynomial k)^(j.val+z.val)).natDegree := Polynomial.natDegree_mul_le
    simp only [Polynomial.natDegree_C,Polynomial.natDegree_X_pow,zero_add] at b
    exact b.trans (Nat.add_le_add (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ z.isLt))
  · rw [dotProduct_comm,←Matrix.toBilin'_apply',ruling_single,ruling_single]
    simp only [term,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      Polynomial.eval_X,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,pow_add,
      Finset.mul_sum,Q,v]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro z _
    ring

variable [IsAlgClosed k] [CharZero k]

/-- A polynomial in the ruling parameter of the sharp blockwise degree
recovers each missing coordinate on a coordinate vector of a ruling. -/
theorem polynomialGraph (h : Fin r) (pos : 0<a h) (large : (∃ i,i≠h ∧ 0<a i) ∨ 2≤a h) :
    ∃ b : Fin r → Polynomial k,(∀ i,(b i).natDegree≤a i+1) ∧
      ∀ t u,D.R (rulingMap a L (some t) u)+(∑ i,u i*(b i).eval t) • D.p∈S := by
  classical
  choose l graph using fun t ↦ D.finiteGraph t h pos large
  let e (i : Fin r) : Vec k r := Pi.single i 1
  have polar (i : Fin r) (j : Fin (a h)) :
      ∃ F : Polynomial k,F.natDegree≤a i+a h ∧ ∀ t,F.eval t=t^j.val*l t (e i) := by
    obtain ⟨q,coord⟩ := D.coordinateNormal h j
    obtain ⟨P,bd,ev⟩ := D.polarPolynomial q i h
    let z : k := if i=h then 2 else 1
    have nz : z≠0 := by dsimp [z];split_ifs <;> norm_num
    refine ⟨Polynomial.C (-z⁻¹)*P,Polynomial.natDegree_mul_le.trans (by simpa using bd),fun t ↦ ?_⟩
    let Y := D.R.comp (rulingMap a L (some t))
    have van (u : Vec k r) : eval (Y u) q.val= -(l t u*(u h*t^j.val)) := by
      have zero : eval (D.R (rulingMap a L (some t) u)+l t u • D.p) q.val=0 := q.property.2 _ (graph t u)
      rw [innerProjectionNormal_graph D.p D.on,eval_linearPullback,coord,rulingMap_finite] at zero
      exact eq_neg_of_add_eq_zero_left zero
    have inc := quadric_normalIncrement q.property.1 (Y (e i)) (Y (e h))
    rw [←Y.map_add,van,van,van] at inc
    have special : (e i) h*l t (e h)= (z-1)*l t (e i) := by
      by_cases eq : i=h
      · subst i; norm_num [e,z]
      · simp [e,z,eq,Ne.symm eq]
    simp only [map_add,Pi.add_apply,show e h h=1 by simp [e]] at inc
    rw [Polynomial.eval_mul,Polynomial.eval_C,ev]
    apply (mul_right_inj' nz).mp
    change z*(-z⁻¹*((quadricHessian k (n+1) q.val *ᵥ Y (e h)) ⬝ᵥ Y (e i)))=_
    rw [←mul_assoc,mul_neg,mul_inv_cancel₀ nz,neg_one_mul]
    linear_combination inc + t^j.val*special
  have bounds (i : Fin r) : ∃ b : Polynomial k,b.natDegree≤a i+1 ∧ ∀ t,b.eval t=l t (e i) := by
    obtain ⟨b,_,eb⟩ := polar i ⟨0,pos⟩
    have base (t : k) : b.eval t=l t (e i) := by simpa using eb t
    let top : Fin (a h) := ⟨a h-1,by omega⟩
    obtain ⟨f,deg,ef⟩ := polar i top
    have eq : f=Polynomial.X^top.val*b := Polynomial.funext (fun t ↦ by simp [base,ef])
    refine ⟨b,?_,base⟩
    by_cases zero : b=0
    · simp [zero]
    rw [eq,Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) zero,Polynomial.natDegree_X_pow] at deg
    change a h-1+b.natDegree≤a i+a h at deg
    omega
  choose b bd ev using bounds
  refine ⟨b,bd,fun t u ↦ ?_⟩
  have decomp : ∑ i,u i • e i=u := by ext i; simp [e,Pi.single_apply]
  have eq : l t u=∑ i,u i*(b i).eval t := by
    conv_lhs => rw [←decomp,map_sum]
    simp [ev]
  exact eq ▸ graph t u

end RulingProjection
end DimensionGrowth.ScrollBlocks
