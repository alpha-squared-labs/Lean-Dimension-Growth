/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Smoothness in a moving plane gives a geometrically irreducible
ternary quadratic in every linear frame of the plane. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k]

theorem quadric_irreducible_of_smooth {n : ℕ} (dimension : 3 ≤ n) (Q : Poly k n) (hom : Q.IsHomogeneous 2)
    (smooth : ∀ x ∈ singularCone Q, x = 0) : Irreducible Q := by
  classical
  have nz : Q ≠ 0 := by
    rintro rfl
    let j : Fin n := ⟨0,by omega⟩
    have eq := smooth (Pi.single j (1:k)) (by simp [singularCone])
    simpa using congrFun eq j
  have deg := hom.totalDegree nz
  refine ⟨fun u ↦ (by have h := (isUnit_iff_totalDegree_of_isReduced.mp u).2; omega),?_⟩
  intro a b factor
  by_contra! units
  have prod : a*b ≠ 0 := factor ▸ nz
  have positive (g : Poly k n) (ng : g ≠ 0) (nonunit : ¬ IsUnit g) : 0 < g.totalDegree := by
    by_contra! le
    have constant := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero le)
    have n : g.coeff 0 ≠ 0 := fun z ↦ ng (by rw [constant,z,map_zero])
    exact nonunit (constant ▸ n.isUnit.map C)
  have pa := positive a (left_ne_zero_of_mul prod) units.1
  have pb := positive b (right_ne_zero_of_mul prod) units.2
  have sumdeg := totalDegree_mul_of_isDomain (left_ne_zero_of_mul prod) (right_ne_zero_of_mul prod)
  rw [← factor,deg] at sumdeg
  obtain ⟨u,_,ea⟩ := affine_linear_of_degree_one a (by omega)
  obtain ⟨v,_,eb⟩ := affine_linear_of_degree_one b (by omega)
  have linear (w : Vec k n) : (linForm w).IsHomogeneous 1 := (homogeneousSubmodule (Fin n) k 1).sum_mem
    fun j _ ↦ (isHomogeneous_X k j).C_mul _
  have top := congrArg (homogeneousComponent 2) factor
  rw [homogeneousComponent_eq_self hom,eb,mul_add,map_add,component_mul_form (isHomogeneous_C _ _),
    component_mul_form (linear v)] at top
  simp only [Nat.zero_le,ite_true,Nat.sub_zero,homogeneousComponent_eq_zero 2 a (by omega),
    zero_mul,zero_add,Nat.reduceLeDiff,Nat.reduceSub] at top
  rw [ea,map_add,homogeneousComponent_of_mem (isHomogeneous_C _ _),homogeneousComponent_eq_self (linear u)] at top
  have split : Q = linForm u * linForm v := by simpa using top
  let A : Matrix (Fin 2) (Fin n) k := ![u,v]
  have ker : LinearMap.ker A.mulVecLin ≠ ⊥ := by
    intro h
    have le := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    simp only [finrank_fin_fun] at le
    omega
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ker
  have eq : A.mulVec x = 0 := LinearMap.mem_ker.mp hx
  have hu : eval x (linForm u) = 0 := by simpa [linForm,Matrix.mulVec,dotProduct,A] using congrFun eq 0
  have hv : eval x (linForm v) = 0 := by simpa [linForm,Matrix.mulVec,dotProduct,A] using congrFun eq 1
  exact nx (smooth x (by simp [singularCone,split,hu,hv]))

theorem ternaryQuadric_irreducible_of_smooth (Q : Poly k 3) (hom : Q.IsHomogeneous 2)
    (smooth : ∀ x ∈ singularCone Q, x = 0) : Irreducible Q :=
  quadric_irreducible_of_smooth le_rfl Q hom smooth

theorem smoothPlaneConic_frame_irreducible (y : Vec k 4) (ny : y ≠ 0) (Q : Poly k 4)
    (hom : Q.IsHomogeneous 2)
    (regular : ∀ z : Vec k 4, dot y z = 0 → eval z Q = 0 → z ≠ 0 → LinearIndependent k ![y,gradientAt Q z])
    (J : Vec k 3 →ₗ[k] Vec k 4) (ij : Function.Injective J)
    (frame : LinearMap.range J = LinearMap.ker (dotProductEquiv k _ y)) : Irreducible (linearPullback J Q) := by
  let m := dotProductEquiv k (Fin 4) y
  obtain ⟨e,one⟩ := (LinearMap.surjective_iff_ne_zero.mpr ((dotProductEquiv k _).map_ne_zero_iff.mpr ny)) 1
  have he : m e = 1 := one
  apply ternaryQuadric_irreducible_of_smooth _ (homogeneous_linearPullback _ hom)
  intro x hx
  by_contra nx
  obtain ⟨on,ann⟩ := (singular_linearPullback_iff J Q x).mp hx
  let g := dotProductEquiv k (Fin 4) (gradientAt Q (J x))
  have kills (z : Vec k 4) (hz : m z = 0) : g z = 0 :=
    (dotProduct_comm ..).trans (ann z (frame.ge hz))
  have equal : g e • m = g := by
    apply LinearMap.ext
    intro z
    have h := kills (z-m z • e) (by simp [he])
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h
    exact (mul_comm ..).trans h.symm
  have proportional : g e • y = gradientAt Q (J x) :=
    (dotProductEquiv k _).injective (((dotProductEquiv k _).map_smul _ _).trans equal)
  have ind := regular (J x) (frame.le ⟨x,rfl⟩) on (fun h ↦ nx (ij (h.trans J.map_zero.symm)))
  exact (linearIndependent_fin2.mp (LinearIndependent.pair_symm_iff.mp ind)).2 (g e) proportional

/-- A frame of the vector plane in which the given smooth intersection
is defined by an irreducible quadratic. -/
theorem smoothPlaneConic_exists_frame (y : Vec k 4) (ny : y ≠ 0) (Q : Poly k 4)
    (hom : Q.IsHomogeneous 2)
    (regular : ∀ z : Vec k 4, dot y z = 0 → eval z Q = 0 → z ≠ 0 →
      LinearIndependent k ![y,gradientAt Q z]) :
    ∃ J : Vec k 3 →ₗ[k] Vec k 4, Function.Injective J ∧
      LinearMap.range J = LinearMap.ker (dotProductEquiv k _ y) ∧
      Irreducible (linearPullback J Q) := by
  let m := dotProductEquiv k (Fin 4) y
  let U := LinearMap.ker m
  have rank : finrank k U + 1 = 4 := by
    simpa only [finrank_fin_fun] using
      Module.Dual.finrank_ker_add_one_of_ne_zero ((dotProductEquiv k _).map_ne_zero_iff.mpr ny)
  let b := (finBasisOfFinrankEq k U (show finrank k U = 3 from Nat.succ.inj rank)).equivFun.symm
  let J := U.subtype.comp b.toLinearMap
  have inj : Function.Injective J := U.subtype_injective.comp b.injective
  have imageJ : LinearMap.range J = U := by
    rw [show J = U.subtype.comp b.toLinearMap from rfl,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr b.surjective),
      Submodule.range_subtype]
  exact ⟨J,inj,imageJ,smoothPlaneConic_frame_irreducible y ny Q hom regular J inj imageJ⟩

end DimensionGrowth
