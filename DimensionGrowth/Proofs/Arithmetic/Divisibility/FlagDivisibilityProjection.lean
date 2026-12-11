/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilProjectionDivisor
public import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibilityCoordinates

/-! For a fixed pivot in a flag quotient, the numerator is homogeneous
in the other quotient coordinates, nonzero, and constant on the original
`D`-cosets. Its divisor is the value of the original hyperplane equation. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {b n : ℕ}

def flagTailLift : Vec k b →ₗ[k] Vec k (b+1) :=
  LinearMap.pi (Fin.cons 0 (fun i ↦ LinearMap.proj i))

private theorem flagSplitHead (L : Vec k (b+1) →ₗ[k] Vec k n) (z : Vec k (b+1)) :
    L z = (z 0) • L (Pi.single 0 1) + L (flagTailLift (Fin.tail z)) := by
  rw [←L.map_smul,←map_add]
  apply congrArg L
  funext i
  cases i using Fin.cases with
  | zero => simp [flagTailLift]
  | succ i => simp [flagTailLift,Fin.tail]

/-- The pivot of a lift vanishes from the cleared, transverse projection. -/
def flagTransverseMap (y : Module.Dual k (Vec k n)) (u : Vec k n) : Vec k n →ₗ[k] Vec k n :=
  (y u) • LinearMap.id - y.smulRight u

theorem flagTransverseMap_apply (y : Module.Dual k (Vec k n)) (u x : Vec k n) :
    flagTransverseMap y u x = (y u) • x - (y x) • u := rfl

/-- For every point of `W`, the numerator on the `b` free columns has
the original value up to the fixed power of the lift denominator. The
hypotheses on the section imply that this numerator is nonzero. -/
theorem flagDivisibility_numerator {W D : Submodule k (Vec k n)} (y : Module.Dual k (Vec k n))
    {d : ℕ} (P : Poly k n) (hom : P.IsHomogeneous d) (dKer : D ≤ LinearMap.ker y)
    (proper : ∃ x ∈ W ⊓ LinearMap.ker y, eval x P ≠ 0)
    (invariant : ∀ x ∈ W ⊓ LinearMap.ker y, ∀ v ∈ D, eval (x+v) P = eval x P)
    (q : Vec k n →ₗ[k] Vec k (b+1)) (ker : ∀ x ∈ W, q x = 0 → x ∈ D)
    (L : Vec k (b+1) →ₗ[k] Vec k n) (into : ∀ z, L z ∈ W) (c : k) (nc : c ≠ 0)
    (lift : ∀ z, q (L z) = c • z) (pivot : y (L (Pi.single 0 1)) ≠ 0) :
    let u := L (Pi.single 0 1)
    let E := linearPullback ((flagTransverseMap y u).comp (L.comp flagTailLift)) P
    E.IsHomogeneous d ∧ E ≠ 0 ∧ ∀ x ∈ W, eval (Fin.tail (q x)) E = c^d * eval (flagTransverseMap y u x) P := by
  intro u E
  let T := flagTransverseMap y u
  have kill : T u = 0 := sub_self _
  have skip (z : Vec k (b+1)) : T (L z) = T (L (flagTailLift (Fin.tail z))) := by
    conv_lhs => rw [flagSplitHead L z]
    rw [map_add, map_smul, show L (Pi.single 0 1) = u from rfl,kill,smul_zero,zero_add]
  have same (x) (hx : x ∈ W) : eval (Fin.tail (q x)) E = c^d * eval (T x) P := by
    let v := L (q x) - c • x
    have hv : v ∈ D := ker v (W.sub_mem (into _) (W.smul_mem _ hx))
      (by dsimp [v]; rw [map_sub,lift,q.map_smul,sub_self])
    have ty : y (T x) = 0 := by simp [T,flagTransverseMap_apply, map_sub,map_smul,smul_eq_mul,mul_comm]
    have wt : T x ∈ W := W.sub_mem (W.smul_mem _ hx) (W.smul_mem _ (into _))
    have base : c • T x ∈ W ⊓ LinearMap.ker y := ⟨W.smul_mem _ wt,by change y (c • T x) = 0; rw [map_smul,ty,smul_zero]⟩
    have yv : y v = 0 := dKer hv
    have eq : T (L (q x)) = c • T x + y u • v := by
      rw [show L (q x) = c • x + v from (add_sub_cancel (c • x) (L (q x))).symm]
      rw [map_add,map_smul,show T v = _ from flagTransverseMap_apply y u v,yv,zero_smul,sub_zero]
    change eval _ (linearPullback _ P) = _
    rw [eval_linearPullback]
    change eval (T (L (flagTailLift (Fin.tail (q x))))) P = _
    rw [←skip,eq,invariant _ base _ (D.smul_mem _ hv),hom.eval_smul]
  refine ⟨homogeneous_linearPullback _ hom,?_,same⟩
  obtain ⟨x,hx,nx⟩ := proper
  intro zero
  have eq := same x hx.1
  have yx : y x = 0 := hx.2
  rw [zero,map_zero,show T x = _ from flagTransverseMap_apply y u x,yx,zero_smul,sub_zero,hom.eval_smul] at eq
  exact (mul_ne_zero (pow_ne_zero _ nc) (mul_ne_zero (pow_ne_zero _ pivot) nx)) eq.symm

/-- On integral original representatives, the nonzero original linear
value divides the transverse numerator. This is valid over every number
field, for any homogeneous degree and also at zeros of the numerator. -/
theorem flagDivisibility_originalIntegral {K : Type} [Field K] [NumberField K]
    {d : ℕ} (P : Poly K n) (hom : P.IsHomogeneous d) (coeff : ∀ m ∈ P.support, IsIntegral ℤ (P.coeff m))
    (y : Module.Dual K (Vec K n)) (u x : Vec K n) (iu : ∀ i, IsIntegral ℤ (u i))
    (ix : ∀ i, IsIntegral ℤ (x i)) (ia : IsIntegral ℤ (y u)) (il : IsIntegral ℤ (y x))
    (nl : y x ≠ 0) (zero : eval x P = 0) : IsIntegral ℤ (eval (flagTransverseMap y u x) P / y x) := by
  apply integralEval_congr_divisor P coeff _ ((y u) • x) _ il nl
  · exact fun i ↦ (ia.mul (ix i)).sub (il.mul (iu i))
  · exact fun i ↦ ia.mul (ix i)
  · intro i
    change IsIntegral ℤ ((y u*x i-y x*u i-y u*x i)/y x)
    rw [show y u*x i-y x*u i-y u*x i = -(y x*u i) by ring,neg_div,mul_div_cancel_left₀ _ nl]
    exact (iu i).neg
  · rw [hom.eval_smul,zero,mul_zero,zero_div]
    exact isIntegral_zero

end DimensionGrowth
