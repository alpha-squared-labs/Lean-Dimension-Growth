/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputCubeResidualSlopes
public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.UnivariatePolynomialWeil
import Mathlib.Tactic.ComputeDegree

/-! For a nonzero cube residual and noncollinear endpoint moments, fixing
the difference of the two slopes produces a quartic or a cubic polynomial.
The original masks remove at most seven points on each slope line. -/
@[expose] public noncomputable section
open Polynomial Finset
open scoped Classical
namespace DimensionGrowth.SixOutputCube
open SixOutputPureAxis
variable {k : Type} [Field k]

def exponent (g P W C D L E b r x w : k) :=
  phase P W C D L E r x w+b*(g*w^3)+r*(g*(w+W)^3)

private def cutPolynomial (P W V U u : k) : Polynomial k :=
  let x := C (u⁻¹)*(C W-(X+C u)*C P)
  let y := x+C P
  let B := C (u⁻¹)*(C U-C V*(X+C u))
  let J := C (u⁻¹)*(C V*X-C U)
  x*y*B*J*(B*y^2+J*x^2)

private theorem cut_eval (P W V U u a : k) : (cutPolynomial P W V U u).eval a=openMask P W V U u a := by
  simp [cutPolynomial,openMask,left,mass,shiftedMass,div_eq_inv_mul]

private def fourth (g P V u : k) := -P*V*g/u
private def third (g P W V U u : k) := 2*g*(P*U+V*W-P*V*u)/u
private def phasePolynomial (g P W V U c d l e u : k) : Polynomial k :=
  let a₂ := (3*V*W*g*u-P*V*g*u^2-3*U*W*g+3*P*U*g*u+d*V-e*P)/u
  let a₁ := (V*W*g*u^2-3*U*W*g*u+P*U*g*u^2+c*V+d*V*u-d*U-l*P+e*W-e*P*u)/u
  let a₀ := (-U*W*g*u^2-c*U-d*U*u+l*W-l*P*u)/u
  C (fourth g P V u)*X^4+C (third g P W V U u)*X^3+C a₂*X^2+C a₁*X+C a₀

private theorem phase_eval (g P W V U c d l e u a : k) (nu : u≠0) (ok : openMask P W V U u a≠0) :
    let x := left P W u a
    let b := (scalars P W V U u a).1
    let r := (scalars P W V U u a).2
    exponent g P W c d l e b r x (a*x)=(phasePolynomial g P W V U c d l e u).eval a := by
  intro x b r
  let B := mass V U u a
  let J := shiftedMass V U u a
  change x*(x+P)*B*J*(B*(x+P)^2+J*x^2)≠0 at ok
  have hx := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ok)))
  have hh := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ok)))
  have a₁ : (a+u)*(x+P)=a*x+W := by dsimp [x,left];field_simp [nu];ring
  have bm : b*x^2=B := div_mul_cancel₀ _ (pow_ne_zero _ hx)
  have rm : r*(x+P)^2=J := div_mul_cancel₀ _ (pow_ne_zero _ hh)
  have changePhase : exponent g P W c d l e b r x (a*x)=
      J*(c+d*(a+u))+(l+e*a)*x+g*(B*a^3*x+J*(a+u)^3*(x+P)) := by
    dsimp only [exponent,phase]
    rw [←a₁,←bm,←rm];ring
  rw [changePhase]
  dsimp only [x,B,J,left,mass,shiftedMass]
  simp only [phasePolynomial,fourth,third,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  field_simp [nu]
  ring

private theorem degree_choices (g P W V U c d l e u : k) (ng : g≠0) (gap' : gap P W V U≠0)
    (nu : u≠0) (odd : ringChar k≠2) :
    (phasePolynomial g P W V U c d l e u).natDegree=4 ∨ (phasePolynomial g P W V U c d l e u).natDegree=3 := by
  by_cases pv : P*V=0
  · right
    have a₄ : fourth g P V u=0 := by simp [fourth,neg_mul,pv]
    have top : P*U+V*W-P*V*u≠0 := by
      rcases mul_eq_zero.mp pv with p|v
      · simpa [gap,p] using gap'
      · simpa [gap,v] using gap'
    have a₃ : third g P W V U u≠0 := div_ne_zero (mul_ne_zero (mul_ne_zero (Ring.two_ne_zero odd) ng) top) nu
    unfold phasePolynomial
    simp only [a₄,map_zero,zero_mul,zero_add]
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · compute_degree
    · simpa [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X] using a₃
  · left
    have a₄ : fourth g P V u≠0 := by
      dsimp [fourth];rw [neg_mul];exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr pv) ng) nu
    unfold phasePolynomial
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_add_le_of_degree_le _ (by compute_degree; decide)
      apply natDegree_add_le_of_degree_le _ (by compute_degree; decide)
      apply natDegree_add_le_of_degree_le _ (by compute_degree; decide)
      apply natDegree_add_le_of_degree_le <;> compute_degree
      decide
    · simpa [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X] using a₄

variable [Fintype k]

private theorem punctured (ψ : AddChar k ℂ) (nt : ψ≠1) (H Q : Polynomial k)
    (dh : H.natDegree≤7) (dq : Q.natDegree=3 ∨ Q.natDegree=4) (odd : ringChar k≠2) (p3 : ringChar k≠3) :
    ‖∑ a : k,if H.eval a≠0 then ψ (Q.eval a) else 0‖≤3*Real.sqrt (residueSize k)+7 := by
  by_cases nh : H=0
  · simp [nh];positivity
  let cut := H.roots.toFinset
  let f (x : k) := ψ (Q.eval x)
  have size : cut.card≤7 := (Multiset.toFinset_card_le _).trans (H.card_roots'.trans dh)
  have nz : (Q.natDegree:k)≠0 := by
    rcases dq with h|h
    · rw [h];norm_cast
      intro zero
      have prime := CharP.char_is_prime k (ringChar k)
      exact p3 ((Nat.dvd_prime_two_le Nat.prime_three prime.two_le).mp ((CharP.cast_eq_zero_iff k (ringChar k) 3).mp (by exact_mod_cast zero)))
    · have two := Ring.two_ne_zero odd
      simpa [h,show (4:k)=2*2 by ring] using (mul_ne_zero two two)
  have full := polynomialPhase_weilBound ψ nt Q nz
  have bound : ‖∑ a : k,f a‖≤3*Real.sqrt (residueSize k) := by
    refine full.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    rcases dq with h|h <;> norm_num [h]
  have small : ‖∑ a ∈ cut,f a‖≤7 := (norm_sum_le ..).trans (by simp [f,AddChar.norm_apply];exact_mod_cast size)
  have rest : (∑ a : k,if H.eval a≠0 then f a else 0)+∑ a∈cut,f a=∑ a : k,f a := by
    rw [←sum_filter,show (univ.filter fun a : k ↦ H.eval a≠0)=univ \ cut from by ext x;simp [cut,Polynomial.mem_roots nh,IsRoot]]
    exact sum_sdiff (subset_univ cut)
  rw [show (∑ a : k,if H.eval a≠0 then ψ (Q.eval a) else 0)=_ from eq_sub_of_add_eq rest]
  exact (norm_sub_le ..).trans (add_le_add bound small)

theorem noncollinear_bound (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (p3 : ringChar k≠3)
    (g P W V U c d l e : k) (ng : g≠0) (gap' : gap P W V U≠0) :
    ‖sumOver ψ P W V U (exponent g P W c d l e)‖≤residueSize k*(3*Real.sqrt (residueSize k)+7) := by
  rw [slope_sum ψ P W V U gap']
  refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ ↦ 3*Real.sqrt (residueSize k)+7) fun u _ ↦ ?_).trans_eq ?_)
  · by_cases nu : u=0
    · simp [nu];positivity
    let H := cutPolynomial P W V U u
    let Q := phasePolynomial g P W V U c d l e u
    have same (a : k) : (if u≠0 ∧ openMask P W V U u a≠0 then
        ψ (exponent g P W c d l e (scalars P W V U u a).1 (scalars P W V U u a).2 (left P W u a) (a*left P W u a)) else 0) =
        if H.eval a≠0 then ψ (Q.eval a) else 0 := by
      rw [show H.eval a=_ from cut_eval P W V U u a]
      by_cases hit : openMask P W V U u a≠0
      · rw [ite_eq_left ⟨nu,hit⟩,ite_eq_left hit,phase_eval g P W V U c d l e u a nu hit]
      · simp [hit]
    simp_rw [same]
    apply punctured ψ nt H Q _ (degree_choices g P W V U c d l e u ng gap' nu odd).symm odd p3
    dsimp only [H,cutPolynomial]
    compute_degree
  · simp [residueSize];ring

end DimensionGrowth.SixOutputCube
