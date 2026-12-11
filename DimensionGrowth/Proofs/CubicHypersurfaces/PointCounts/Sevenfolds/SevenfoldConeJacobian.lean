/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldConeResidualPolar
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext

/-! In a binary-Veronese presentation, the mixed part of the fourth
quadric pairs the base plane perfectly with its normal quotient.
Consequently every normal parameter outside the base has rank three. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {M : NormalForms k 4 4}

structure BinaryVeroneseFrame (M : NormalForms k 4 4) where
  scale : k
  scale_ne : scale≠0
  B : Matrix (Fin 2) (Fin 4) k
  rank : B.rank=2
  first : M.outputs 0=C scale*(linForm (B 0))^2
  middle : M.outputs 1=C scale*linForm (B 0)*linForm (B 1)
  last : M.outputs 3=C scale*(linForm (B 1))^2
  base : ∀ x∈B.mulVecLin.ker,M.mapValue x=0
  essential : ∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0

namespace BinaryVeroneseFrame

variable (D : BinaryVeroneseFrame M)

abbrev W := D.B.mulVecLin.ker
abbrev A (_ : BinaryVeroneseFrame M) := quadricHessian k 4 (M.outputs 2)

theorem dimension : finrank k D.W=2 := by
  have size := D.B.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,D.rank,finrank_fin_fun] at size
  exact Nat.add_left_cancel (show 2+finrank k D.W=2+2 from size)

private theorem linValue (v x : Vec k 4) : eval x (linForm v)=v ⬝ᵥ x := by simp [linForm,dotProduct]

private theorem pairDerivative (c : k) (u v z w : Vec k 4) :
    eval z (polar (C c*linForm u*linForm v) w)=
      c*((u ⬝ᵥ w)*(v ⬝ᵥ z)+(u ⬝ᵥ z)*(v ⬝ᵥ w)) := by
  simp only [polar,pderiv_mul,pderiv_C,zero_mul,zero_add,pderiv_linForm,map_sum,smul_eq_C_mul,
    map_mul,eval_C,map_add,linValue,mul_add,Finset.sum_add_distrib]
  generalize v ⬝ᵥ z=V
  generalize u ⬝ᵥ z=U
  simp only [dotProduct,Finset.sum_mul,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

private theorem firstDerivatives (z w : Vec k 4) :
    eval z (polar (M.outputs 0) w)=D.scale*(2*((D.B*ᵥz) 0)*((D.B*ᵥw) 0)) ∧
    eval z (polar (M.outputs 1) w)=D.scale*((D.B*ᵥw) 0*((D.B*ᵥz) 1)+(D.B*ᵥz) 0*((D.B*ᵥw) 1)) ∧
    eval z (polar (M.outputs 3) w)=D.scale*(2*((D.B*ᵥz) 1)*((D.B*ᵥw) 1)) := by
  have sq (u : Vec k 4) : C D.scale*(linForm u)^2=C D.scale*linForm u*linForm u := by ring
  simp only [D.first,D.middle,D.last,sq,pairDerivative]
  change _=D.scale*(2*(D.B 0 ⬝ᵥ z)*(D.B 0 ⬝ᵥ w)) ∧ _ ∧ _=D.scale*(2*(D.B 1 ⬝ᵥ z)*(D.B 1 ⬝ᵥ w))
  exact ⟨by ring,rfl,by ring⟩

theorem lastDerivative (z w : Vec k 4) : eval z (polar (M.outputs 2) w)=(D.A*ᵥw) ⬝ᵥ z := by
  obtain ⟨sym,rows,_⟩ := quadricHessian_spec (M.quadratic 2)
  have grad : gradientAt (M.outputs 2) z=D.A*ᵥz := by
    funext i; change eval z (pderiv i _)=_; rw [rows,linValue]; rfl
  rw [eval_polar_eq_dot_gradient,grad]
  exact (sym.dotProduct_mulVec_comm (x:=w) (y:=z)).trans (dotProduct_comm ..)

private theorem firstVanish (w : Vec k 4) (mem : w∈D.W) (z : Vec k 4) :
    eval z (polar (M.outputs 0) w)=0 ∧ eval z (polar (M.outputs 1) w)=0 ∧ eval z (polar (M.outputs 3) w)=0 := by
  obtain ⟨a,b,c⟩ := D.firstDerivatives z w
  simp only [show D.B*ᵥw=0 from mem,Pi.zero_apply,mul_zero,zero_mul,add_zero] at a b c
  exact ⟨a,b,c⟩

private theorem paired [Infinite k] (z : Vec k 4) (off : z∉D.W) : ∃ w∈D.W,(D.A*ᵥw) ⬝ᵥ z≠0 := by
  let g := (dotProductEquiv k (Fin 4)).toLinearMap.comp (D.A.mulVecLin.comp D.W.subtype)
  have inject : Function.Injective g := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro w hw
    apply Subtype.ext
    apply D.essential
    intro i
    change polar (M.outputs i) w.val=0
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    obtain ⟨a,b,c⟩ := D.firstVanish w w.property v
    fin_cases i
    · exact a
    · exact b
    · exact (D.lastDerivative v w).trans (DFunLike.congr_fun hw v)
    · exact c))
  let h := g.dualMap.comp (Module.evalEquiv k (Vec k 4)).toLinearMap
  have sur : Function.Surjective h := (LinearMap.dualMap_surjective_of_injective inject).comp (Module.evalEquiv k _).surjective
  have dim := h.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Subspace.dual_finrank_eq,D.dimension,finrank_fin_fun] at dim
  have isotropic : D.W≤h.ker := by
    intro v hv
    apply LinearMap.ext
    intro w
    change (D.A*ᵥw.val) ⬝ᵥ v=0
    rw [←D.lastDerivative]
    exact polar_vanishes_on_subspace (fun a ha ↦ congrFun (D.base a ha) 2) w.property v hv
  have same : D.W=h.ker := Submodule.eq_of_le_of_finrank_le isotropic (by
    rw [D.dimension]; exact (Nat.add_left_cancel (show 2+finrank k h.ker=2+2 from dim)).le)
  by_contra! zero
  apply off
  rw [same]
  exact LinearMap.ext fun w ↦ zero w.val w.property

private theorem jacobianRow (z w : Vec k 4) (i : Fin 4) :
    ((jacobian M.outputs z)*ᵥw) i=eval z (polar (M.outputs i) w) := by
  rw [eval_polar_eq_dot_gradient]
  exact dotProduct_comm .. 

theorem jacobianOffBase [CharZero k] (z : Vec k 4) (off : z∉D.W) : 3≤(jacobian M.outputs z).rank := by
  let J := (jacobian M.outputs z).mulVecLin
  have subset : J.ker≤D.W := by
    intro w hw
    have zeros (i : Fin 4) : eval z (polar (M.outputs i) w)=0 := (jacobianRow z w i).symm.trans (congrFun (show J w=0 from hw) i)
    obtain ⟨h₀,h₁,h₃⟩ := D.firstDerivatives z w
    have a := (mul_eq_zero.mp (h₀.symm.trans (zeros 0))).resolve_left D.scale_ne
    have b := (mul_eq_zero.mp (h₁.symm.trans (zeros 1))).resolve_left D.scale_ne
    have c := (mul_eq_zero.mp (h₃.symm.trans (zeros 3))).resolve_left D.scale_ne
    change D.B*ᵥ w=0
    by_cases first : (D.B*ᵥz) 0=0
    · have second : (D.B*ᵥz) 1≠0 := fun h ↦ off (show D.B*ᵥz=0 from funext (fun i ↦ by fin_cases i <;> assumption))
      have zero₁ := (mul_eq_zero.mp c).resolve_left (mul_ne_zero (by norm_num) second)
      rw [first,zero_mul,add_zero] at b
      have zero₀ := (mul_eq_zero.mp b).resolve_right second
      funext i; fin_cases i <;> assumption
    · have zero₀ := (mul_eq_zero.mp a).resolve_left (mul_ne_zero (by norm_num) first)
      rw [zero₀,zero_mul,zero_add] at b
      have zero₁ := (mul_eq_zero.mp b).resolve_left first
      funext i; fin_cases i <;> assumption
  obtain ⟨w,mem,active⟩ := D.paired z off
  have smaller : J.ker<D.W := lt_of_le_of_ne subset (fun eq ↦ active (by
    rw [←D.lastDerivative,←jacobianRow]
    exact congrFun (show J w=0 from (show w∈J.ker from eq ▸ mem)) 2))
  have less := Submodule.finrank_lt_finrank_of_lt smaller
  have size := J.finrank_range_add_finrank_ker
  rw [D.dimension] at less
  have total : (jacobian M.outputs z).rank + finrank k J.ker=4 := by
    rw [←Matrix.finrank_range_mulVecLin]; exact size.trans (finrank_fin_fun k)
  omega

theorem tangentOnBase (z w : Vec k 4) (mem : w∈D.W) (orth : (D.A*ᵥw) ⬝ᵥ z=0) :
    ∀ i,eval z (polar (M.outputs i) w)=0 := by
  obtain ⟨a,b,c⟩ := D.firstVanish w mem z
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact (D.lastDerivative z w).trans orth
  · exact c

end BinaryVeroneseFrame
end DimensionGrowth
