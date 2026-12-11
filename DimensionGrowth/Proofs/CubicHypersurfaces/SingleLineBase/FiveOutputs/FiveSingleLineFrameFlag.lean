/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineKernelCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineSquareHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFreeKernels

/-! The three kernels of a ground presentation give the polar flag used
to count the occupied fibres of the original four-normal quotient. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.FiveSingleLine

theorem frameFlag {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) {G : Poly k 4} (cubic : G.IsHomogeneous 3)
    (L : Vec k n →ₗ[k] Vec k 5 × Vec k 4) (sur : Function.Surjective L)
    (form : ∀ x,eval x F=dot (L x).1 (ternarySquareCentreMap (Fin.tail (L x).2))+eval (L x).2 G) :
    let N := (LinearMap.snd k (Vec k 5) (Vec k 4)).comp L
    let P := (LinearMap.funLeft k k Fin.succ).comp N
    let Q := (LinearMap.funLeft k k (![1,2] : Fin 2 → Fin 4)).comp N
    SingleLinePolarFlag F N.ker P.ker Q.ker := by
  intro N P Q
  have nSur : Function.Surjective N := fun w ↦ (sur (0,w)).imp fun _ h ↦ congrArg Prod.snd h
  have pSur : Function.Surjective P := fun w ↦ (nSur (Fin.cons 0 w)).imp fun v h ↦ by
    change Fin.tail (N v)=w
    rw [h,Fin.tail_cons]
  have qSur : Function.Surjective Q := fun w ↦ (nSur ![0,w 0,w 1,0]).imp fun v h ↦ by
    change (LinearMap.funLeft k k (![1,2] : Fin 2 → Fin 4)) (N v)=w
    rw [h]
    exact funext fun i ↦ by fin_cases i <;> rfl
  have dim {m} (A : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective A) : finrank k A.ker + m = n := by
    have rank := A.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
    omega
  have sub : N.ker≤P.ker := fun x h ↦ by
    change Fin.tail (N x)=0
    rw [show N x=0 from h]
    rfl
  refine ⟨dim _ nSur,dim _ pSur,dim _ qSur,sub,?_,?_,?_,?_⟩
  · intro x hx
    exact funext fun i ↦ by fin_cases i <;> first | exact congrFun (show P x=0 from hx) 0
                                                     | exact congrFun (show P x=0 from hx) 1
  · intro x hx
    apply (cubicHessian_self_zero_iff hom x).mp
    have gradient : gradientAt F x=0 := by
      funext i
      have eq := axisPolar cubic L form x (Pi.single i 1) (sub hx)
      rw [show (L x).2=0 from hx] at eq
      rw [eval_polar_eq_dot_gradient] at eq
      change Pi.single i (1:k) ⬝ᵥ gradientAt F x = _ at eq
      simpa only [single_dotProduct,one_mul,Pi.zero_apply,zero_pow (by decide : 2≠0),zero_mul] using eq
    rw [cubicHessian_mul_self hom,gradient,smul_zero]
  · intro h hh v hv x
    rw [freePolar cubic L form hh,freePolar cubic L form hh]
    change dot (L h).1 (ternarySquareCentreMap (P (x+v)))=_
    rw [map_add,show P v=0 from hv,add_zero]
    rfl
  · intro h hh x hx
    rw [freePolar cubic L form hh]
    have xy : (L x).2 1=0 ∧ (L x).2 2=0 :=
      ⟨congrFun (show Q x=0 from hx) 0, congrFun (show Q x=0 from hx) 1⟩
    have zero : ternarySquareCentreMap (Fin.tail (L x).2)=0 := by
      funext i
      fin_cases i <;> simp [ternarySquareCentreMap,Fin.tail,xy.1,xy.2]
    rw [zero]
    exact dotProduct_zero _

end DimensionGrowth.FiveSingleLine
