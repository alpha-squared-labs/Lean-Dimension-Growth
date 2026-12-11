/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalEvenPlane
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalScalarCoefficients
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalFreeCurveRows
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres

/-! When the original covector or gradient misses one of the dense
coefficient identities, the normalized scalar average saves a half-power
even though an exceptional scalar pair may have full plane amplitude. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay
variable {k : Type} [Field k] [Fintype k]

@[expose] def densePhysical (Q : Pencil k 6) (I : Fin 6 ↪ Fin 7) (F : Poly k 9) (z : Vec k 18) : Prop :=
  let h := front (m:=9) (n:=9) z
  let w := back (m:=9) (n:=9) z
  let g := gradientAt F h
  denseRayCoefficients Q (front (m:=7) (n:=2) w ∘ I) (front (n:=2) g ∘ I) (back (m:=7) (n:=2) w) (back (m:=7) g)

theorem sparsePlane_average (E : ℕ) : ∃ (A : ℝ) (p₀ : ℕ),1≤A ∧ ∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)] [NeZero (3:k)],p₀<ringChar k → ∀ (P : Pencil k 7) (I : Fin 6 ↪ Fin 7) (F : Poly k 9),F.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (d : ℕ) (H : Poly k 2) (pos : 0<d),d≤E → ∀ (form : H.IsHomogeneous d),let M := EndpointOpen.ofForm H form pos
    (∀ t,M.test t → (P.matrix t).rank=6 ∧ ((P.matrix t).submatrix I I).det≠0) →
    (∀ t,M.test t → eta P t=0) → ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (z : Vec k 18),
    ¬densePhysical (principalPencil P I) I F z → ‖scalarPlaneAverage (freeCurveTerm P F ψ M.test M z)‖≤A*residueSize k^(11/2:ℝ) := by
  obtain ⟨A,p,nA,saved⟩ := varyingPlane_fixedPair 7 E
  refine ⟨A+2,max p 2,by linarith,?_⟩
  intro k _ _ _ _ char P I F hom model d H pos cap form M chart van ψ nt z outside
  let X := residueSize k
  let T := freeCurveTerm P F ψ M.test M z
  let Q := principalPencil P I
  let h := front (m:=9) (n:=9) z
  let w := back (m:=9) (n:=9) z
  let v := front (m:=7) (n:=2) w ∘ I
  let D := front (n:=2) (gradientAt F h) ∘ I
  let l := back (m:=7) (n:=2) w
  let e := back (m:=7) (n:=2) (gradientAt F h)
  let Bad := univ.filter fun u : k ↦ rayLinearForm Q (v+u • D) (l+u • e)=0 ∧ rayInverseForm Q (v+u • D)=0
  let Y := univ.filter fun a : Vec k 2 ↦ a 0*a 1*(a 0+a 1)≠0 ∧ pairScale a∈Bad
  have count : (Y.card:ℝ)≤2*X := by
    change (Y.card:ℝ)≤2*(Fintype.card k:ℝ)
    exact_mod_cast (livePairs_overScales Bad).trans (Nat.mul_le_mul_right _ (planeExceptionalScales Q v D l e outside))
  have qp : 0<X := Nat.cast_pos.mpr Fintype.card_pos
  have qo : 1≤X := by unfold X residueSize;exact_mod_cast Fintype.card_pos (α:=k)
  have speak (a : Vec k 2) : ‖T a‖≤A*X^(11/2:ℝ)+(if a∈Y then X^(6:ℝ) else 0) := by
    by_cases dead : T a=0
    · rw [dead,norm_zero];apply add_nonneg (mul_nonneg nA (Real.rpow_nonneg qp.le _));split_ifs <;> positivity
    have hit : front (n:=2) (gradientAt F h)∈curveFrequencySpace P M.test ∧ pairFrequency F h w a∈curveFrequencySpace P M.test := by
      by_contra absent;exact dead (ite_eq_right absent)
    have eq : T a=genericPairTerm ψ F M.test M.test h w a := ite_eq_left hit
    have live : a 0*a 1*(a 0+a 1)≠0 := by intro zero;exact dead (eq.trans (ite_eq_right (not_not.mpr zero)))
    by_cases rare : a∈Y
    · rw [eq,ite_eq_left rare]
      have hi := genericPair_planeBound ψ nt (by omega) hom P model M.test M (fun t ht ↦ (chart t ht).1) z a
      apply (show ‖genericPairTerm ψ F M.test M.test h w a‖≤X^(6:ℝ) by norm_num [X] at hi ⊢;exact hi).trans
      exact le_add_of_nonneg_left (mul_nonneg nA (Real.rpow_nonneg qp.le _))
    rw [eq,ite_eq_right rare,add_zero]
    have varies : rayLinearForm Q (v+pairScale a • D) (l+pairScale a • e)≠0 ∨ rayInverseForm Q (v+pairScale a • D)≠0 := by
      by_contra! flat
      exact rare (mem_filter.mpr ⟨mem_univ _,live,mem_filter.mpr ⟨mem_univ _,flat⟩⟩)
    have lo := saved k (by omega) P I F hom model d H pos cap form chart van ψ nt z a varies
    norm_num at lo
    exact lo
  apply average_norm_le
  have tot := sum_le_sum (fun a (_ : a∈(univ : Finset (Vec k 2))) ↦ speak a)
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const] at tot
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,filter_mem_eq_inter,univ_inter] at tot
  change (∑ a,‖T a‖)≤X^2*((A+2)*X^(11/2:ℝ))
  apply tot.trans
  have spare : X^(6:ℝ)≤X^(13/2:ℝ) := Real.rpow_le_rpow_of_exponent_le qo (by norm_num)
  calc
    _ ≤ X^2*(A*X^(11/2:ℝ))+(2*X)*X^(13/2:ℝ) := add_le_add (le_refl _) (mul_le_mul count spare (Real.rpow_nonneg qp.le _) (by positivity))
    _ = _ := by
      rw [show (13/2:ℝ)=1+11/2 by norm_num,Real.rpow_add qp,Real.rpow_one];ring

end DimensionGrowth.MovingRadical
