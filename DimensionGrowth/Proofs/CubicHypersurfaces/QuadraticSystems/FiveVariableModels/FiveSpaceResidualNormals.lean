/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSplitTraceWitness
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSquareTraceCount
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.InvariantResidualHeight
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChowGrid

/-! The linear normals of the residual quadric on a wholly vanishing
split-polar trace. They are computed from a single short displacement;
their heights are measured in the original coordinates. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- A box point outside a vanishing trace gives the entire polynomial
identity on its hyperplane, including all nonintegral points. -/
theorem residual_normalEquation {F : Poly k n} (hom : F.IsHomogeneous 3) (W : Submodule k (Vec k n))
    (a s : Vec k n) (sw : s ∈ W) (off : a ⬝ᵥ s ≠ 0) (root : eval s F=0)
    (van : ∀ z ∈ W, a ⬝ᵥ z=0 → eval z F=0) : ∀ z ∈ W,
      (a ⬝ᵥ s)^2*eval z F=(a ⬝ᵥ z)*eval z (traceResidualQuadric F a s) := by
  intro z zw
  by_cases on : a ⬝ᵥ z=0
  · rw [on,zero_mul,van z zw on,mul_zero]
  have p := traceResidualQuadric_secant hom a s z
  have yz : eval ((a ⬝ᵥ s) • z - (a ⬝ᵥ z) • s) F=0 := van _
    (W.sub_mem (W.smul_mem _ zw) (W.smul_mem _ sw)) (by simp [dotProduct_sub,dotProduct_smul,mul_comm])
  simp only [yz,root,mul_zero,sub_zero] at p
  apply mul_left_cancel₀ off
  linear_combination -p

omit [CharZero k] in
/-- The difference of a quadratic along u is its original Hessian
normal paired with x, plus its quadratic value at u. -/
theorem quadric_normalIncrement [NeZero (2:k)] {Q : Poly k n} (hom : Q.IsHomogeneous 2) (x u : Vec k n) :
    eval (x+u) Q=eval x Q+((quadricHessian k n Q)*ᵥ u) ⬝ᵥ x+eval u Q := by
  let M := quadricHessian k n Q
  obtain ⟨sym,_,values⟩ := quadricHessian_spec hom
  have diag (z : Vec k n) : z ⬝ᵥ M *ᵥ z=2*eval z Q := values z
  have total := diag (x+u)
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,diag,diag,
    sym.dotProduct_mulVec_comm (x:=u) (y:=x)] at total
  change eval (x+u) Q=eval x Q+(M*ᵥ u) ⬝ᵥ x+eval u Q
  rw [dotProduct_comm (M*ᵥ u) x]
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  linear_combination -total

/-- For every singular displacement in the trace the original polar
equals the trace normal times the Hessian normal of the residual,
up to the same nonzero square for every direction. -/
theorem residual_polarNormal {F : Poly k n} (hom : F.IsHomogeneous 3) (W : Submodule k (Vec k n))
    (a s : Vec k n) (sw : s ∈ W) (off : a ⬝ᵥ s ≠ 0) (root : eval s F=0)
    (van : ∀ z ∈ W, a ⬝ᵥ z=0 → eval z F=0) {u : Vec k n} (uw : u ∈ W) (au : a ⬝ᵥ u=0)
    (sing : u ∈ singularCone F) : ∀ z ∈ W, (a ⬝ᵥ s)^2*eval z (polar F u) =
      (a ⬝ᵥ z)*(((quadricHessian k n (traceResidualQuadric F a s))*ᵥ u) ⬝ᵥ z) := by
  intro z zw
  let Q := traceResidualQuadric F a s
  have zero : gradientAt F u=0 := funext sing.2
  have qu : eval u Q=0 := by
    dsimp only [Q]
    rw [traceResidualQuadric_value,au,zero_mul,sub_zero,eval_polar_eq_dot_gradient,zero]
    simp [dot]
  have inc := quadric_normalIncrement (traceResidualQuadric_homogeneous hom a s) z u
  change eval (z+u) Q=eval z Q+(((quadricHessian k n Q)*ᵥ u) ⬝ᵥ z)+eval u Q at inc
  have before := residual_normalEquation hom W a s sw off root van z zw
  have after := residual_normalEquation hom W a s sw off root van (z+u) (W.add_mem zw uw)
  change _ = _*eval z Q at before
  change _ = _*eval (z+u) Q at after
  have add := cubic_add_polars hom z u
  rw [sing.1,add_zero,eval_polar_eq_dot_gradient F z u,zero] at add
  simp only [dot,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero] at add
  rw [add,inc,qu,add_zero,dotProduct_add,au,add_zero] at after
  change _ = (a ⬝ᵥ z)*(((quadricHessian k n Q)*ᵥ u) ⬝ᵥ z)
  linear_combination after-before

omit [CharZero k] in
/-- Agreement after multiplication by the trace covector yields
agreement of linear covectors on the entire hyperplane. -/
theorem cancelTraceNormal (W : Submodule k (Vec k n)) (a b s : Vec k n)
    (sw : s ∈ W) (off : a ⬝ᵥ s ≠ 0) (van : ∀ z ∈ W, (a ⬝ᵥ z)*(b ⬝ᵥ z)=0) :
    ∀ z ∈ W, b ⬝ᵥ z=0 := by
  intro z zw
  by_cases az : a ⬝ᵥ z=0
  · have sb := (mul_eq_zero.mp (van _ sw)).resolve_left off
    have sum := van _ (W.add_mem sw zw)
    rw [dotProduct_add,dotProduct_add,az,add_zero,sb,zero_add] at sum
    exact (mul_eq_zero.mp sum).resolve_left off
  · exact (mul_eq_zero.mp (van _ zw)).resolve_left az

/-- The coefficient height of a residual Hessian normal is controlled
by the original coefficient height times the height of its direction. -/
theorem quadric_normalHeight (K : Type) [Field K] [NumberField K] (n : ℕ) (positive : 0 < n) :
    ∃ c > (0:ℝ), ∀ (Q : Poly K n) (u : Vec K n), Q.IsHomogeneous 2 →
      Height.mulHeight ((quadricHessian K n Q)*ᵥ u) ≤ c*coeffHeight Q*Height.mulHeight u := by
  have : Nonempty (Fin n) := ⟨⟨0,positive⟩⟩
  let tests (i : Fin n × Fin n) : Poly K n →ₗ[K] K :=
    (LinearMap.proj i.2).comp ((LinearMap.proj i.1).comp (quadricHessian K n))
  obtain ⟨c,hc,height⟩ := fixedPolynomialFunctionals_height tests 2
  let m := (Nat.card (Fin n):ℝ)^Height.totalWeight K
  have mp : 0 < m := pow_pos (Nat.cast_pos.mpr Nat.card_pos) _
  refine ⟨m*c,mul_pos mp (zero_lt_one.trans_le hc),?_⟩
  intro Q u hom
  let M (i : Fin n × Fin n) := tests i Q
  change Height.mulHeight (fun i ↦ ∑ j, M (i,j)*u j) ≤ _
  refine (Height.mulHeight_linearMap_apply_le M u).trans ?_
  change m*Height.mulHeight M*Height.mulHeight u ≤ _
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (height Q hom.totalDegree_le) mp.le).trans_eq
    (mul_assoc ..).symm) (Height.mulHeight_pos _).le

end DimensionGrowth
