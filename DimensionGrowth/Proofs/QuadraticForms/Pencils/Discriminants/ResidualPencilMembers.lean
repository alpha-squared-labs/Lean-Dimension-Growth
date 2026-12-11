/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.ResidualPencilForms
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-! Every smooth residual conic occurs at a rational parameter of the
explicit pencil. Its entire geometric cone is recovered, including when
there are no projective points over the ground field. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
namespace CubicLinePencil

variable {k : Type} [Field k] {F : Poly k 4} {L : Submodule k (Vec k 4)}

/-- On a plane through L the two normals restrict to scalar multiples
of the residual line equation. Cancelling this nonzero linear factor
identifies the residual quadratic polynomial over the ground field. -/
theorem liftResidualEquation [Infinite k] (P : CubicLinePencil F L) (J : Matrix (Fin 4) (Fin 3) k)
    (ij : Function.Injective J.mulVec) (u : Vec k 3) (nu : u ≠ 0) (Q : Poly k 3)
    (cut : linearPullback J.mulVecLin F = linForm u * Q)
    (line : L = (LinearMap.ker (dotProductEquiv k (Fin 3) u)).map J.mulVecLin) :
    ∃ t : Vec k 2, t ≠ 0 ∧ linearPullback J.mulVecLin (P.residualQuadric t) = Q ∧
      linearPullback J.mulVecLin (linForm (P.planeNormal t)) = 0 := by
  let f := dotProductEquiv k (Fin 3) u
  obtain ⟨x₀,one⟩ := (LinearMap.surjective_iff_ne_zero.mpr ((dotProductEquiv k _).map_ne_zero_iff.mpr nu)) 1
  let a := P.normals.mulVec (J.mulVec x₀)
  have values (x : Vec k 3) : P.normals.mulVec (J.mulVec x) = f x • a := by
    let y := x - f x • x₀
    have hy : y ∈ LinearMap.ker f := by
      change f (x-f x • x₀) = 0
      rw [map_sub,map_smul,one,smul_eq_mul,mul_one,sub_self]
    have inL : J.mulVec y ∈ L := line ▸ (show J.mulVec y ∈ (LinearMap.ker f).map J.mulVecLin from ⟨y,hy,rfl⟩)
    have z := LinearMap.mem_ker.mp (P.kernel.ge inL)
    apply sub_eq_zero.mp
    exact (show P.normals.mulVec (J.mulVec (x-f x • x₀)) =
      P.normals.mulVec (J.mulVec x) - f x • a by simp [Matrix.mulVec_sub,Matrix.mulVec_smul,a]).symm.trans z
  have na : a ≠ 0 := by
    intro zero
    have h : J.mulVec x₀ ∈ L := P.kernel ▸ (show J.mulVec x₀ ∈ LinearMap.ker P.normals.mulVecLin from zero)
    obtain ⟨z,hz,eq⟩ := line ▸ h
    exact one_ne_zero ((one.symm.trans (congrArg f (ij eq).symm)).trans hz)
  let t : Vec k 2 := ![-a 1,a 0]
  have nt : t ≠ 0 := by
    intro z
    apply na
    funext i
    fin_cases i
    · exact congrFun z 1
    · exact neg_eq_zero.mp (show -a 1 = 0 from congrFun z 0)
  have lin (i : Fin 2) : linearPullback J.mulVecLin (linForm (P.normals i)) = C (a i)*linForm u := by
    apply MvPolynomial.funext
    intro x
    have val := congrFun (values x) i
    simpa [eval_linearPullback,linForm,dotProduct,Matrix.mulVec,f,mul_comm] using val
  have nonzero : linForm u ≠ 0 := by
    intro z
    have eq := congrArg (eval x₀) z
    have zero : f x₀ = 0 := by simpa [linForm,f,dotProduct] using eq
    exact one_ne_zero (one.symm.trans zero)
  refine ⟨t,nt,?_,?_⟩
  · apply mul_left_cancel₀ nonzero
    have h := congrArg (linearPullback J.mulVecLin) P.equation
    rw [cut,map_add,map_mul,map_mul,lin,lin] at h
    rw [h]
    have const (a : k) : linearPullback J.mulVecLin (C a) = C a := (linearPullback J.mulVecLin).commutes a
    simp only [residualQuadric,t,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
      map_sub,map_mul,map_neg,const]
    ring
  · apply MvPolynomial.funext
    intro x
    rw [eval_linearPullback,map_zero]
    have h := P.normal_value t (J.mulVec x)
    rw [values] at h
    change eval (J.mulVec x) (linForm (P.planeNormal t)) = 0
    rw [show eval (J.mulVec x) (linForm (P.planeNormal t)) = dot (P.planeNormal t) (J.mulVec x) by
      simp [linForm,dot],h]
    change -(a 1)*(f x*a 0)+a 0*(f x*a 1) = 0
    ring

def member (P : CubicLinePencil F L) (t : Vec k 2) : Set (Vec (Alg k) 4) :=
  {z | dot (algebraMap k (Alg k) ∘ P.planeNormal t) z = 0 ∧ eval z (geometric (P.residualQuadric t)) = 0}

/-- Keep the plane frame and the irreducible equation after identifying a
smooth member. They are used to compare incidence forms on this member. -/
theorem residualConic_framedMember [Infinite k] (P : CubicLinePencil F L) (S : Set (Vec (Alg k) 4))
    (data : residualConicOnLine F L S) : ∃ t : Vec k 2, t ≠ 0 ∧ S = P.member t ∧
      ∃ J : Matrix (Fin 4) (Fin 3) k, let ι := algebraMap k (Alg k)
        LinearMap.range (J.map ι).mulVecLin = LinearMap.ker (dotProductEquiv (Alg k) _ (ι ∘ P.planeNormal t)) ∧
        geoForm 2 (linearPullback J.mulVecLin (P.residualQuadric t)) := by
  obtain ⟨J,Q,u,ij,g,nu,cut,line,lift⟩ := data
  obtain ⟨t,nt,residual,normal⟩ := P.liftResidualEquation J ij u nu Q cut line
  let ι := algebraMap k (Alg k)
  let M := (J.map ι).mulVecLin
  let y := P.planeNormal t
  let f := dotProductEquiv (Alg k) (Fin 4) (ι ∘ y)
  have n : y ≠ 0 := P.normal_ne_zero nt
  have ny : ι ∘ y ≠ 0 := fun eq ↦ n (funext fun i ↦ ι.injective ((congrFun eq i).trans ι.map_zero.symm))
  have mapL : geometric (linForm y) = linForm (ι ∘ y) := by simp [geometric,linForm,ι]
  have mz : linearPullback M (linForm (ι ∘ y)) = 0 := by
    rw [← mapL]
    simpa only [M,ι,geometric,linearPullback_baseChange,Matrix.toMatrix'_mulVecLin,map_zero] using
      congrArg (MvPolynomial.map (σ := Fin 3) ι) normal
  have values (x : Vec (Alg k) 3) : f (M x) = 0 := by
    have eq := congrArg (eval x) mz
    rw [eval_linearPullback,map_zero] at eq
    simpa [linForm,f,dotProduct] using eq
  have hi : Function.Injective M := Matrix.mulVec_injective_iff.mpr
    ((linearIndependent_algebraMap_comp_iff (S := Alg k) (v := J.col)).mpr (Matrix.mulVec_injective_iff.mp ij))
  have eq : LinearMap.range M = LinearMap.ker f := by
    apply Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨x,rfl⟩; exact values x)
    have rk := Module.Dual.finrank_ker_add_one_of_ne_zero (show f ≠ 0 from (dotProductEquiv _ _).map_ne_zero_iff.mpr ny)
    rw [finrank_fin_fun] at rk
    rw [LinearMap.finrank_range_of_inj hi,finrank_fin_fun]
    omega
  have polynomial : linearPullback M (geometric (P.residualQuadric t)) = geometric Q := by
    simpa only [M,ι,geometric,linearPullback_baseChange,Matrix.toMatrix'_mulVecLin] using
      congrArg (MvPolynomial.map (σ := Fin 3) ι) residual
  have zeroAt (x : Vec (Alg k) 3) : eval (M x) (geometric (P.residualQuadric t)) = eval x (geometric Q) :=
    (eval_linearPullback M x _).symm.trans (congrArg (eval x) polynomial)
  refine ⟨t,nt,?_,J,eq,residual ▸ g⟩
  rw [lift]
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨values x,(zeroAt x).trans hx⟩
  · intro z hz
    obtain ⟨x,hx⟩ := (eq.ge (show z ∈ LinearMap.ker f from hz.1) : z ∈ LinearMap.range M)
    exact ⟨x,(zeroAt x).symm.trans (hx ▸ hz.2),hx⟩

theorem residualConic_is_member [Infinite k] (P : CubicLinePencil F L) (S : Set (Vec (Alg k) 4))
    (data : residualConicOnLine F L S) : ∃ t : Vec k 2, t ≠ 0 ∧ S = P.member t := by
  obtain ⟨t,nt,member,_⟩ := P.residualConic_framedMember S data
  exact ⟨t,nt,member⟩

end CubicLinePencil
end DimensionGrowth
