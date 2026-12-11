/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.SmoothConicFrames
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagRankThree
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The remaining members of a pencil of maximal rank two are either
irreducible over the ground field or have two distinct rational
factor hyperplanes. All degenerations have already been cut out by
the fixed two-row minor. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem rankTwoQuadric_distinctFactors {k : Type} [Field k] [Infinite k] {n : ℕ} {Q : Poly k n}
    (hom : Q.IsHomogeneous 2) (nz : Q ≠ 0) (red : ¬Irreducible Q) (high : 2 ≤ effective Q) :
    ∃ a b : Vec k n, a ≠ 0 ∧ b ≠ 0 ∧ Q=linForm a*linForm b ∧
      (dotProductEquiv k _ a).ker ≠ (dotProductEquiv k _ b).ker := by
  classical
  have deg := hom.totalDegree nz
  have unit : ¬IsUnit Q := fun h ↦ by have := (isUnit_iff_totalDegree_of_isReduced.mp h).2; omega
  obtain ⟨f,g,factor,nf,ng⟩ : ∃ f g, Q=f*g ∧ ¬IsUnit f ∧ ¬IsUnit g := by
    by_contra! regular
    exact red ⟨unit,fun f g eq ↦ or_iff_not_imp_left.mpr (regular f g eq)⟩
  have prod : f*g≠0 := factor ▸ nz
  have positive (p : Poly k n) (nonzero : p≠0) (nonunit : ¬IsUnit p) : 0 < p.totalDegree := by
    by_contra! le
    have c := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero le)
    have nc : p.coeff 0≠0 := fun z ↦ nonzero (by rw [c,z,map_zero])
    exact nonunit (c ▸ nc.isUnit.map C)
  have pf := positive f (left_ne_zero_of_mul prod) nf
  have pg := positive g (right_ne_zero_of_mul prod) ng
  have degrees := totalDegree_mul_of_isDomain (left_ne_zero_of_mul prod) (right_ne_zero_of_mul prod)
  rw [← factor,deg] at degrees
  obtain ⟨a,_,fa⟩ := affine_linear_of_degree_one f (by omega)
  obtain ⟨b,_,fb⟩ := affine_linear_of_degree_one g (by omega)
  have linear (u : Vec k n) : (linForm u).IsHomogeneous 1 := (homogeneousSubmodule (Fin n) k 1).sum_mem
    fun i _ ↦ (isHomogeneous_X k i).C_mul _
  have top := congrArg (homogeneousComponent 2) factor
  rw [homogeneousComponent_eq_self hom,fb,mul_add,map_add,component_mul_form (isHomogeneous_C _ _),
    component_mul_form (linear b)] at top
  simp only [Nat.zero_le,ite_true,Nat.sub_zero,homogeneousComponent_eq_zero 2 f (by omega),
    zero_mul,zero_add,Nat.reduceLeDiff,Nat.reduceSub] at top
  rw [fa,map_add,homogeneousComponent_of_mem (isHomogeneous_C _ _),homogeneousComponent_eq_self (linear a)] at top
  have split : Q=linForm a*linForm b := by simpa using top
  have na : a≠0 := fun z ↦ nz (by simp [split,z,linForm])
  have nb : b≠0 := fun z ↦ nz (by simp [split,z,linForm])
  refine ⟨a,b,na,nb,split,?_⟩
  intro same
  let W := (dotProductEquiv k _ a).ker
  let M := quadricHessian k n Q
  have dim : finrank k W+1=n := by
    simpa [W] using (dotProductEquiv k _ a).finrank_ker_add_one_of_ne_zero ((dotProductEquiv k _).map_ne_zero_iff.mpr na)
  have sub : W ≤ M.mulVecLin.ker := by
    intro x wx
    have ax : a ⬝ᵥ x=0 := wx
    have bx : b ⬝ᵥ x=0 := show x ∈ (dotProductEquiv k _ b).ker from same ▸ wx
    have value (v : Vec k n) : eval x (linForm v)=v ⬝ᵥ x := by simp [linForm,dotProduct]
    change M*ᵥ x=0
    funext i
    change M i ⬝ᵥ x=0
    rw [← value,show linForm (M i)=pderiv i Q from ((quadricHessian_spec hom).2.1 i).symm,split,pderiv_mul]
    simp [value,ax,bx]
  have rk := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun] at rk
  change M.rank+finrank k M.mulVecLin.ker=n at rk
  have e : M.rank=effective Q := quadricHessian_rank_effective hom
  have bound := Submodule.finrank_mono sub
  omega

/-- A two-dimensional image of the polar map on A contains a
rank-two member under the dimensions of the eight-variable branch. -/
theorem eightVariableRadical_rankTwoMember {k : Type} [Field k] [CharZero k] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) (eff : effective F=8) (A : Submodule k (Vec k n))
    (dim : finrank k A+6=n) : ∃ u ∈ A, 2 ≤ effective (polar F u) := by
  obtain ⟨u,hu,high⟩ := normalFlag_radical_rankTwo hom A (by omega)
  rw [← cubicHessianMap_apply hom] at high
  exact ⟨u,hu,(quadricHessian_rank_effective (cubicPolar_homogeneous hom u)) ▸ high⟩

end DimensionGrowth
