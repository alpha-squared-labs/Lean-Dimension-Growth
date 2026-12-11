/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveIsotropicSlope
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals

/-! On the marked hyperplane a ternary quadratic always has a geometric
isotropic direction. An isotropic null direction gives a binary form in a
frame retaining the marked coordinate. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k]

theorem ternaryQuadric_hyperplaneRoot [IsAlgClosed k] [NeZero (2:k)]
    (Q : Poly k 3) (hom : Q.IsHomogeneous 2) : ∃ g : Vec k 3,g≠0 ∧ g 0=0 ∧ eval g Q=0 := by
  let x : Vec k 3 := ![0,1,0]
  let y : Vec k 3 := ![0,0,1]
  let A := eval x Q
  let B := ((quadricHessian k 3 Q)*ᵥy) ⬝ᵥ x
  let C := eval y Q
  by_cases zero : C=0
  · exact ⟨y,fun h ↦ one_ne_zero (congrFun h 2),rfl,zero⟩
  obtain ⟨s,sq⟩ := IsAlgClosed.exists_pow_nat_eq (B^2-4*A*C) (by decide : 0<2)
  let r := (s-B)/(2*C)
  have root : A+r*B+r^2*C=0 := by
    dsimp only [r]
    field_simp [zero,mul_ne_zero (NeZero.ne (2:k)) zero]
    linear_combination sq
  refine ⟨x+r • y,fun h ↦ (one_ne_zero : (1:k)≠0) (by simpa [x,y] using congrFun h 1),by simp [x,y],?_⟩
  rw [quadric_normalIncrement hom,mulVec_smul,smul_dotProduct,smul_eq_mul,hom.eval_smul]
  exact root

theorem ternaryQuadric_nullCylinder [NeZero (2:k)] (Q : Poly k 3) (hom : Q.IsHomogeneous 2)
    (g v : Vec k 3) (ng : g≠0) (g0 : g 0=0) (gz : eval g Q=0) (null : (quadricHessian k 3 Q)*ᵥg=0)
    (v0 : v 0=0) (live : eval v Q≠0) :
    ∃ (W : Vec k 3 ≃ₗ[k] Vec k 3) (A B C : k),C≠0 ∧ (∀ t,W t 0=t 0) ∧
      ∀ (y z w μ : k),eval (W ![y,z,w]) Q=μ ↔ (2*C*z+B*y)^2=(B^2-4*C*A)*y^2+4*C*μ := by
  obtain ⟨W,wy,wg⟩ := normalLastAxis g g0 ng
  let Y := W ![1,0,0]
  let Z := W ![0,1,0]
  let A := eval Y Q
  let B := ((quadricHessian k 3 Q)*ᵥZ) ⬝ᵥ Y
  let C := eval Z Q
  have eq (y z w : k) : eval (W ![y,z,w]) Q=A*y^2+B*y*z+C*z^2 := by
    have frame : W ![y,z,w]=y • Y+z • Z+w • g := by
      rw [←wg,show Y=_ from rfl,show Z=_ from rfl,←map_smul,←map_smul,←map_smul,←map_add,←map_add]
      apply congrArg W;funext i;fin_cases i <;> simp
    rw [frame,quadric_normalIncrement hom,mulVec_smul,null,smul_zero,zero_dotProduct,hom.eval_smul,gz,
      mul_zero,add_zero,add_zero,quadric_normalIncrement hom,mulVec_smul,smul_dotProduct,dotProduct_smul,
      hom.eval_smul,hom.eval_smul]
    change y^2*A+z*(y*B)+z^2*C=_
    ring
  have nc : C≠0 := by
    intro e
    let t := W.symm v
    have h0 : t 0=0 := (wy t).symm.trans ((congrFun (W.apply_symm_apply v) 0).trans v0)
    have coords : ![0,t 1,t 2]=t := by funext i;fin_cases i <;> simp [h0]
    have read := eq 0 (t 1) (t 2)
    rw [coords,show W t=v from W.apply_symm_apply v] at read
    exact live (by simpa [e] using read)
  refine ⟨W,A,B,C,nc,wy,fun y z w μ ↦ ?_⟩
  rw [eq]
  constructor
  · intro h;linear_combination 4*C*h
  · intro h
    apply mul_left_cancel₀ (show (4:k)*C≠0 from mul_ne_zero (by simpa only [show (4:k)=2*2 by norm_num] using mul_ne_zero (NeZero.ne (2:k)) (NeZero.ne (2:k))) nc)
    linear_combination h

end DimensionGrowth
