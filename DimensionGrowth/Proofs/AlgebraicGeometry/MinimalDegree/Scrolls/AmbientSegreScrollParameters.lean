/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientScrollProducts
import all DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientScrollNormalCharts
import Mathlib.Algebra.MvPolynomial.Funext

/-! A common Segre parameter chart for the actual scrolls. Every
prescribed rank-one decomposition of a specified original point lifts,
with its own radical coordinates and its two specified factors. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.ScrollMinorPresentation

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {J I : Ideal (Poly k n)} {Q G : Poly k n}

/-- The two rank-one factors and the two relatively prime masks can
be chosen in the same frame as every fibre lift. -/
theorem rankFour_parameters (M : ScrollMinorPresentation J Q) (rank : effective Q=4) :
    ∃ (m : ℕ) (P : Fin n → Poly k m) (v w : Fin 2 → Poly k m),
      IsRelPrime (v 0*w 0) (v 1*w 1) ∧ (∀ i j,aeval P (M.entry i j.castSucc)=v i*w j) ∧
      ∀ x (a b : Fin 2 → k),M.blockMap x=vecMulVec a b →
        ∃ y,scrollParameterValue P y=x ∧ ∀ i,eval y (v i)=a i ∧ eval y (w i)=b i := by
  obtain ⟨r,E,frame⟩ := M.rankFour_frame rank
  let P := inFrame E.toLinearMap (segreInput k r)
  let z (i : Fin 4) : Poly k (r+4) := X (i.natAdd r)
  let v : Fin 2 → Poly k (r+4) := ![z 0,z 1]
  let w : Fin 2 → Poly k (r+4) := ![z 2,z 3]
  have values (t : Vec k r) (a b c d : k) :
      scrollParameterValue P (Fin.append t ![a,b,c,d])=E (Fin.append t ![a*c,a*d,b*c,b*d]) :=
    (inFrame_value ..).trans (congrArg E (segreInput_value t a b c d))
  refine ⟨r+4,P,v,w,segreScroll_masks (Fin.natAddEmb r),fun i j ↦ MvPolynomial.funext fun y ↦ ?_,?_⟩
  · obtain ⟨t,a,b,c,d,rfl⟩ := ScrollMatrixBlock.splitFourVector y
    rw [scrollParameter_eval,values,←M.blockMap_apply,frame,map_mul]
    fin_cases i <;> fin_cases j <;> simp [v,w,z,Fin.append_right]
  · intro x a b block
    obtain ⟨y,rfl⟩ := E.surjective x
    obtain ⟨t,a₀,b₀,c₀,d₀,rfl⟩ := ScrollMatrixBlock.splitFourVector y
    have same := (frame t a₀ b₀ c₀ d₀).symm.trans block
    have rel (u v : Fin 2) := congrFun (congrFun same u) v
    have aa : a₀=a 0*b 0 := rel 0 0
    have ab : b₀=a 0*b 1 := rel 0 1
    have ba : c₀=a 1*b 0 := rel 1 0
    have bb : d₀=a 1*b 1 := rel 1 1
    refine ⟨Fin.append t ![a 0,a 1,b 0,b 1],?_,fun i ↦ ?_⟩
    · rw [values,aa,ab,ba,bb]
    · fin_cases i <;> simp [v,w,z,Fin.append_right]

/-- On the polynomial parameter space the localized component
product globalizes to an actual identity up to a nonzero scalar. -/
theorem twoRulings_scalar [IsAlgClosed k] (M : ScrollMinorPresentation I Q) (N : ScrollMinorPresentation J Q)
    (rank : effective Q=4) (pair : Ideal.span {Q,G}=I⊓J) (prime : J.IsPrime) (distinct : ¬I≤J)
    (swap : Bool) (aligned : ∀ x,N.blockMap x=if swap then (M.blockMap x)ᵀ else M.blockMap x) :
    ∃ s : k,s≠0 ∧ ∀ (x : Vec k n) (a b : Fin 2 → k),M.blockMap x=vecMulVec a b →
      let t := if swap then b else a
      eval x G=s*((a 0*eval x (M.bottomRow 2)-a 1*eval x (M.topRow 2))*
        (t 0*eval x (N.bottomRow 2)-t 1*eval x (N.topRow 2))) := by
  obtain ⟨m,P,v,w,rel,first,lift⟩ := M.rankFour_parameters rank
  let v' := if swap then w else v
  let w' := if swap then v else w
  have second (i j : Fin 2) : aeval P (N.entry i j.castSucc)=v' i*w' j := by
    apply MvPolynomial.funext
    intro y
    rw [scrollParameter_eval,←N.blockMap_apply,aligned]
    cases swap with
    | false => exact (M.blockMap_apply ..).trans ((scrollParameter_eval ..).symm.trans (congrArg (eval y) (first i j)))
    | true =>
      change M.blockMap _ j i=eval y (w i*v j)
      rw [M.blockMap_apply,←scrollParameter_eval,first,mul_comm]
  have masks (i : Fin 2) : v i*w i=v' i*w' i := by cases swap <;> simp [v',w',mul_comm]
  obtain ⟨s,nz,scalar⟩ := scrollDivisors_scalar_of_chartIdeals _ _ _ _ rel
    (M.parameter_chart_product N pair prime distinct P v w v' w' first second 0 0 0 0 (masks 0))
    (M.parameter_chart_product N pair prime distinct P v w v' w' first second 1 1 1 1 (masks 1))
  refine ⟨s,nz,fun x a b eq ↦ ?_⟩
  obtain ⟨y,above,marks⟩ := lift x a b eq
  have values := congrArg (eval y) scalar
  cases swap <;> simpa only [v',ite_true,ite_false,Bool.false_eq_true,scrollParameter_eval,above,
    map_mul,map_sub,eval_C,fun i ↦ (marks i).1,fun i ↦ (marks i).2] using values

end DimensionGrowth.ScrollMinorPresentation
