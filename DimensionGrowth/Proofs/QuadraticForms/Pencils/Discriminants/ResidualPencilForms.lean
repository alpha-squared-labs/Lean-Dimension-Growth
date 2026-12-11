/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ResidualConicLines
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The pencil of residual conics to a rational line on a cubic. Write
the equation as m₀Q₀+m₁Q₁. In the plane t₀m₀+t₁m₁=0 its residual
equation is t₁Q₀−t₀Q₁. Evaluating its incidence equation on a fixed
test line therefore gives a binary cubic. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

structure CubicLinePencil (F : Poly k 4) (L : Submodule k (Vec k 4)) where
  normals : Matrix (Fin 2) (Fin 4) k
  surjective : Function.Surjective normals.mulVec
  kernel : LinearMap.ker normals.mulVecLin = L
  quadrics : Fin 2 → Poly k 4
  quadratic : ∀ i, (quadrics i).IsHomogeneous 2
  equation : F = quadrics 0 * linForm (normals 0) + quadrics 1 * linForm (normals 1)

/-- A cubic vanishing along a line belongs to the ideal of two
independent linear equations of the line, with quadratic coefficients. -/
theorem cubicLinePencil_exists [Infinite k] (F : Poly k 4) (hom : F.IsHomogeneous 3)
    (L : Submodule k (Vec k 4)) (line : L ∈ surfaceLines F) : Nonempty (CubicLinePencil F L) := by
  classical
  have two := L.finrank_quotient_add_finrank
  rw [line.1,finrank_fin_fun] at two
  let b := finBasisOfFinrankEq k (Vec k 4 ⧸ L) (show finrank k (Vec k 4 ⧸ L) = 2 by omega)
  let f := b.equivFun.toLinearMap.comp L.mkQ
  let A := f.toMatrix'
  have val (x : Vec k 4) : A.mulVec x = f x := f.toMatrix'_mulVec x
  have onto : Function.Surjective f := b.equivFun.surjective.comp (LinearMap.range_eq_top.mp L.range_mkQ)
  have ker (x) : f x = 0 ↔ x ∈ L := by
    change b.equivFun (L.mkQ x) = 0 ↔ _
    rw [b.equivFun.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero L
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let P := LinearMap.id (R := k) (M := Vec k 4) - s.comp f
  have inside (x : Vec k 4) : P x ∈ L := (ker _).mp (by
    change f (x-s (f x)) = 0
    rw [map_sub,show f (s (f x)) = f x from DFunLike.congr_fun hs (f x),sub_self])
  have zero : linearPullback P F = 0 := MvPolynomial.funext fun x ↦
    (eval_linearPullback P x F).trans ((line.2 _ (inside x)).trans (map_zero _).symm)
  let m (i : Fin 2) := linForm (A i)
  let I : Ideal (Poly k 4) := Ideal.span {m 0,m 1}
  let π := Ideal.Quotient.mkₐ k I
  have eval_m (i) (x : Vec k 4) : eval x (m i) = f x i := by
    rw [← val x]
    simp [m,linForm,Matrix.mulVec,dotProduct]
  have ident : π.comp (linearPullback P) = π := by
    ext j
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_pair.mpr
    refine ⟨-C (s.toMatrix' j 0),-C (s.toMatrix' j 1),MvPolynomial.funext fun x ↦ ?_⟩
    simp only [map_add,map_sub,map_mul,map_neg,eval_C,eval_X,eval_m]
    change _ = eval x (linearPullback P (X j)) - x j
    rw [eval_linearPullback,eval_X]
    change _ = (x-s (f x)) j - x j
    rw [← s.toMatrix'_mulVec,Pi.sub_apply]
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    ring
  have belongs : F ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (show π F = 0 from
    (DFunLike.congr_fun ident F).symm.trans (by change π (linearPullback P F) = 0; rw [zero,map_zero]))
  obtain ⟨U,V,factor⟩ := Ideal.mem_span_pair.mp belongs
  have lin (i) : (m i).IsHomogeneous 1 := (homogeneousSubmodule (Fin 4) k 1).sum_mem
    fun j _ ↦ (isHomogeneous_X k j).C_mul _
  have top := congrArg (homogeneousComponent 3) factor
  rw [map_add,component_mul_form (lin 0),component_mul_form (lin 1),homogeneousComponent_eq_self hom] at top
  refine ⟨⟨A,fun z ↦ by obtain ⟨x,hx⟩ := onto z; exact ⟨x,(val x).trans hx⟩,
    Submodule.ext (fun x ↦ (show A.mulVec x = 0 ↔ x ∈ L by rw [val]; exact ker x)),
    ![homogeneousComponent 2 U,homogeneousComponent 2 V],?_,top.symm⟩⟩
  intro i
  fin_cases i <;> exact homogeneousComponent_isHomogeneous ..

namespace CubicLinePencil

variable {F : Poly k 4} {L : Submodule k (Vec k 4)} (P : CubicLinePencil F L)

/-- Extend the two normal equations and quadratic forms together. -/
def baseChange {E : Type} [Field E] (ι : k →+* E) :
    CubicLinePencil (MvPolynomial.map ι F) (LinearMap.ker (P.normals.map ι).mulVecLin) where
  normals := P.normals.map ι
  surjective := by
    obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp P.surjective
    apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    exact ⟨B.map ι,by rw [← Matrix.map_mul,hB,Matrix.map_one _ ι.map_zero ι.map_one]⟩
  kernel := rfl
  quadrics i := MvPolynomial.map ι (P.quadrics i)
  quadratic i := (P.quadratic i).map ι
  equation := by
    simpa [linForm] using congrArg (MvPolynomial.map (σ := Fin 4) ι) P.equation

def planeNormal (t : Vec k 2) : Vec k 4 := t 0 • P.normals 0 + t 1 • P.normals 1

def residualQuadric (t : Vec k 2) : Poly k 4 := C (t 1)*P.quadrics 0 - C (t 0)*P.quadrics 1

theorem normal_value (t : Vec k 2) (x : Vec k 4) :
    dot (P.planeNormal t) x = t 0 * P.normals.mulVec x 0 + t 1 * P.normals.mulVec x 1 := by
  change (t 0 • P.normals 0 + t 1 • P.normals 1) ⬝ᵥ x = _
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct]
  rfl

theorem normal_ne_zero {t : Vec k 2} (nt : t ≠ 0) : P.planeNormal t ≠ 0 := by
  intro z
  apply nt
  funext i
  obtain ⟨x,hx⟩ := P.surjective (Pi.single i 1)
  have e := P.normal_value t x
  rw [z,hx] at e
  fin_cases i <;> simpa [dot,Pi.single_apply] using e.symm

theorem residualQuadric_homogeneous (t : Vec k 2) : (P.residualQuadric t).IsHomogeneous 2 :=
  ((P.quadratic 0).C_mul _).sub ((P.quadratic 1).C_mul _)

/-- The two chart identities apply on all members of the projective
pencil, also when one of its two parameters is zero. -/
theorem residualQuadric_onPlane (t : Vec k 2) (x : Vec k 4) (hx : dot (P.planeNormal t) x = 0) :
    t 1 * eval x F = P.normals.mulVec x 0 * eval x (P.residualQuadric t) ∧
    t 0 * eval x F = -P.normals.mulVec x 1 * eval x (P.residualQuadric t) := by
  have e := (P.normal_value t x).symm.trans hx
  have val (i) : eval x (linForm (P.normals i)) = P.normals.mulVec x i := by
    simp [linForm,Matrix.mulVec,dotProduct]
  have f := congrArg (eval x) P.equation
  simp only [map_add,map_mul,val] at f
  simp only [residualQuadric,map_sub,map_mul,eval_C,f]
  constructor
  · linear_combination (eval x (P.quadrics 1))*e
  · linear_combination (eval x (P.quadrics 0))*e

/-- Multiplication by the parameter gives the intersection vector in the test line. -/
def testMatrix (v w : Vec k 4) : Matrix (Fin 4) (Fin 2) k :=
  Matrix.of fun j i ↦ P.normals.mulVec v i * w j - P.normals.mulVec w i * v j

/-- The binary cubic for one test line, as a polynomial over the ground field. -/
def incidenceForm (v w : Vec k 4) : Poly k 2 :=
  X 1 * linearPullback (P.testMatrix v w).mulVecLin (P.quadrics 0) -
    X 0 * linearPullback (P.testMatrix v w).mulVecLin (P.quadrics 1)

theorem incidenceForm_spec (v w : Vec k 4) :
    (P.incidenceForm v w).IsHomogeneous 3 ∧ ∀ t : Vec k 2, eval t (P.incidenceForm v w) =
      eval (dot (P.planeNormal t) v • w - dot (P.planeNormal t) w • v) (P.residualQuadric t) := by
  let B := P.testMatrix v w
  have values (t : Vec k 2) : B.mulVec t = dot (P.planeNormal t) v • w - dot (P.planeNormal t) w • v := by
    funext j
    simp only [P.normal_value,B,testMatrix,Matrix.mulVec,Matrix.of_apply,dotProduct,Fin.sum_univ_two,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  let q (i : Fin 2) := linearPullback B.mulVecLin (P.quadrics i)
  have hq (i) : (q i).IsHomogeneous 2 := homogeneous_linearPullback _ (P.quadratic i)
  refine ⟨((isHomogeneous_X k 1).mul (hq 0)).sub ((isHomogeneous_X k 0).mul (hq 1)),?_⟩
  intro t
  change eval t (X 1*q 0-X 0*q 1) = _
  simp only [map_sub,map_mul,eval_X,q,eval_linearPullback,Matrix.mulVecLin_apply,values,
    residualQuadric,eval_C]

theorem incidence_binaryCubic (v w : Vec k 4) :
    ∃ g : Poly k 2, g.IsHomogeneous 3 ∧ ∀ t : Vec k 2, eval t g =
      eval (dot (P.planeNormal t) v • w - dot (P.planeNormal t) w • v) (P.residualQuadric t) :=
  ⟨_,P.incidenceForm_spec v w⟩

theorem incidenceForm_map {E : Type} [Field E] (ι : k →+* E) (v w : Vec k 4) :
    MvPolynomial.map ι (P.incidenceForm v w) = (P.baseChange ι).incidenceForm (ι ∘ v) (ι ∘ w) := by
  have normal (z : Vec k 4) (i : Fin 2) : (P.normals.map ι).mulVec (ι ∘ z) i = ι (P.normals.mulVec z i) := by
    simp [Matrix.mulVec,dotProduct]
  have mat : (P.testMatrix v w).map ι = (P.baseChange ι).testMatrix (ι ∘ v) (ι ∘ w) := by
    ext j i
    simp only [testMatrix,Matrix.map_apply,Matrix.of_apply,baseChange,Function.comp_apply,normal,map_sub,map_mul]
  simp only [incidenceForm,map_sub,map_mul,map_X,linearPullback_baseChange,Matrix.toMatrix'_mulVecLin,mat]
  rfl

/-- The binary cubic incidence tests have no simultaneous projective
zero over the algebraic closure, including at reducible pencil members. -/
theorem incidence_noBasepoint [IsAlgClosed k] (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (t : Vec k 2) (nt : t ≠ 0) : ∃ v w : Vec k 4,
      eval (dot (P.planeNormal t) v • w - dot (P.planeNormal t) w • v) (P.residualQuadric t) ≠ 0 := by
  let f := dotProductEquiv k (Fin 4) (P.planeNormal t)
  have nf : f ≠ 0 := (dotProductEquiv k _).map_ne_zero_iff.mpr (P.normal_ne_zero nt)
  have rank := Module.Dual.finrank_ker_add_one_of_ne_zero nf
  rw [finrank_fin_fun] at rank
  obtain ⟨w,hw,nonzero⟩ := irreducibleCubic_properPlane F hom irr (LinearMap.ker f) (Nat.succ.inj rank)
  have zero : dot (P.planeNormal t) w = 0 := hw
  obtain ⟨v,hv⟩ := (LinearMap.surjective_iff_ne_zero.mpr nf) 1
  refine ⟨v,w,?_⟩
  rw [show dot (P.planeNormal t) v = 1 from hv,zero,one_smul,zero_smul,sub_zero]
  intro z
  obtain ⟨eq₁,eq₀⟩ := P.residualQuadric_onPlane t w zero
  rw [z,mul_zero] at eq₁ eq₀
  have h₀ := (mul_eq_zero.mp eq₀).resolve_right nonzero
  have h₁ := (mul_eq_zero.mp eq₁).resolve_right nonzero
  apply nt
  funext i
  fin_cases i
  · exact h₀
  · exact h₁

end CubicLinePencil
end DimensionGrowth
