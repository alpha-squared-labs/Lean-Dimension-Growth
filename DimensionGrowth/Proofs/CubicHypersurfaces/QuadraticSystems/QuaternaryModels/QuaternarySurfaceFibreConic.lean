/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternarySurfaceFibrePlane
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TernaryPolarPencil

/-! Every contracted surface level of a quaternary five-output system
provides a plane-conic presentation on the original four normal coordinates. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k]

theorem quaternarySurfaceFibre_proportionalPlane_of_three {f : ℕ} (hf : 3≤f) (M : NormalForms k 4 f) (y : Vec k f) (ny : y≠0)
    (dim : 2≤affineDim (M.fiber y)) :
    ∃ (i : Fin f) (J : Vec k 3 →ₗ[k] Vec k 4),y i≠0 ∧ Function.Injective J ∧
      ∀ j x,y i*eval (J x) (M.outputs j)=y j*eval x (linearPullback J (M.outputs i)) := by
  obtain ⟨i,L,hi,prime,hom,div⟩ := quaternarySurfaceFibre_linearFactor_of_three hf M y ny dim
  obtain ⟨a,eq⟩ := homogeneous_one hom
  have na : a≠0 := fun z ↦ prime.ne_zero (by rw [eq,z]; simp [linForm])
  let H := (dotProductEquiv k _ a).ker
  have dh : finrank k H=3 := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero ((dotProductEquiv k _).map_ne_zero_iff.mpr na)
    rw [finrank_fin_fun] at this
    change finrank k H+1=4 at this
    omega
  let basis := finBasisOfFinrankEq k H dh
  let J := frameEmbedding basis
  have inject := frameEmbedding_injective basis
  have jl (x) : eval (J x) L=0 := by
    rw [eq]
    have inside : J x∈H := (basis.equivFun.symm x).property
    simpa only [linForm,map_sum,map_mul,eval_C,eval_X,dotProduct] using
      (show a ⬝ᵥ J x=0 from inside)
  let Q := linearPullback J (M.outputs i)
  have rel (j) (x) : y i*eval (J x) (M.outputs j)=y j*eval x Q := by
    obtain ⟨P,p⟩ := div j
    have z := congrArg (eval (J x)) p
    rw [map_sub,map_mul,map_mul,map_mul,eval_C,eval_C,jl,zero_mul,sub_eq_zero] at z
    exact z.trans (by rw [show eval x Q=eval (J x) (M.outputs i) from eval_linearPullback ..])
  exact ⟨i,J,hi,inject,rel⟩

theorem quaternarySurfaceFibre_proportionalPlane (M : NormalForms k 4 5) (y : Vec k 5) (ny : y≠0)
    (dim : 2≤affineDim (M.fiber y)) :
    ∃ (i : Fin 5) (J : Vec k 3 →ₗ[k] Vec k 4),y i≠0 ∧ Function.Injective J ∧
      ∀ j x,y i*eval (J x) (M.outputs j)=y j*eval x (linearPullback J (M.outputs i)) :=
  quaternarySurfaceFibre_proportionalPlane_of_three (by decide) M y ny dim

/-- Any nonzero surface fibre supplies a marked conic of positive rank,
uniformly in the zero fibre and in the remaining cubic. -/
theorem quaternarySurfaceFibre_vanishesOnPlaneConic [CharZero k] (M : NormalForms k 4 5)
    (y : Vec k 5) (ny : y≠0) (dim : 2≤affineDim (M.fiber y)) : M.vanishesOnPlaneConic 1 := by
  obtain ⟨i,J,hi,inj,rel⟩ := quaternarySurfaceFibre_proportionalPlane M y ny dim
  let Q := linearPullback J (M.outputs i)
  let A := quadricHessian k 3 Q
  obtain ⟨sym,_,ev⟩ := quadricHessian_spec (homogeneous_linearPullback J (M.quadratic i))
  have val (x) : quad A x=2*eval x Q := ev x
  by_cases zero : A=0
  · refine ⟨J,1,inj,isSymm_one,by simp,fun j ↦ ⟨0,fun x ↦ ?_⟩⟩
    have v := val x
    rw [zero,show quad (0 : Mat k 3) x=0 by simp [quad,dot],eq_comm,mul_eq_zero] at v
    have e := rel j x
    change y i*eval (J x) (M.outputs j)=y j*eval x Q at e
    rw [v.resolve_left (by norm_num),mul_zero,mul_eq_zero] at e
    simpa using e.resolve_left hi
  have rank : A.rank≠0 := by
    intro h
    have bot := Submodule.finrank_eq_zero.mp (A.finrank_span_range_row.trans h)
    apply zero
    ext t j
    have mem : A.row t∈Submodule.span k (Set.range A.row) := Submodule.subset_span (Set.mem_range_self t)
    rw [bot] at mem
    exact congrFun (show A.row t=0 from mem) j
  refine ⟨J,A,inj,sym,Nat.one_le_iff_ne_zero.mpr rank,fun j ↦ ⟨y j/(y i*2),fun x ↦ ?_⟩⟩
  have e : y i*eval (J x) (M.outputs j)=y j*eval x Q := rel j x
  rw [val]
  field_simp [hi]
  linear_combination e

end DimensionGrowth
