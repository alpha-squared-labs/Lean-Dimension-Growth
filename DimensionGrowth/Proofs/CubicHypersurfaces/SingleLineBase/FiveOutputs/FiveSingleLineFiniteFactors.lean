/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSplitPolar
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-! A rank-two symmetric pencil with a marked zero. Two independent
marked gradients force a common factor over the original field. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth
variable {k : Type} [Field k] [CharZero k] {n : ℕ}

omit [CharZero k] in
private theorem threeRowDet (T : Mat k 3) (low : T.rank≤2)
    (z : T 0 0=0) (o : T 0 1=1) (o' : T 1 0=1)
    (s : T 2 0=T 0 2) (s' : T 2 1=T 1 2) :
    T 2 2=T 0 2*(2*T 1 2-T 1 1*T 0 2) := by
  have det : T.det=0 := by
    by_contra nz
    have full := rank_of_det_ne_zero nz
    norm_num at full
    omega
  rw [det_fin_three,z,o,o',s,s'] at det
  linear_combination -det

omit [CharZero k] in
/-- At an isotropic point with nonzero differential, a rank-two quadratic
form is the product of that differential and a linear form taking value
two at the point. No scalar extension is used. -/
theorem fiveSingleLineFinite_markedFactor (A : Mat k n) (p : Vec k n) (sym : A.IsSymm)
    (low : A.rank≤2) (zero : A.toBilin' p p=0) (active : A.toBilin' p≠0) :
    ∃ m : Module.Dual k (Vec k n),m p=2 ∧ ∀ x,A.toBilin' x x=A.toBilin' p x*m x := by
  obtain ⟨e,unit⟩ := (LinearMap.surjective_iff_ne_zero.mpr active) 1
  have comm (x y : Vec k n) : A.toBilin' y x=A.toBilin' x y := by
    simpa only [Matrix.toBilin'_apply'] using (sym.dotProduct_mulVec_comm (x:=y) (y:=x))
  refine ⟨(2:k) • A.toBilin' e-(A.toBilin' e e) • A.toBilin' p,?_,?_⟩
  · change 2*A.toBilin' e p-A.toBilin' e e*A.toBilin' p p=2
    rw [comm p e,unit,zero,mul_one,mul_zero,sub_zero]
  intro x
  let u : Fin 3 → Vec k n := ![p,e,x]
  let N := Matrix.of u
  let T := N*(A*Nᵀ)
  have entry (i j : Fin 3) : T i j=A.toBilin' (u i) (u j) := by
    simp only [T,N,Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply,Matrix.toBilin'_apply',dotProduct,Matrix.mulVec]
  have small : T.rank≤2 := (rank_mul_le_right N (A*Nᵀ)).trans ((rank_mul_le_left A Nᵀ).trans low)
  have eq := threeRowDet T small ((entry 0 0).trans zero) ((entry 0 1).trans unit)
    ((entry 1 0).trans ((comm p e).trans unit)) ((entry 2 0).trans ((comm p x).trans (entry 0 2).symm))
    ((entry 2 1).trans ((comm e x).trans (entry 1 2).symm))
  rw [entry,entry,entry,entry] at eq
  exact eq

/-- A linear family of quaternary or higher-dimensional quadrics of rank
at most two through `p`, with two independent differentials there, has
one common rational linear factor, normalized to take value two at `p`. -/
theorem fiveSingleLineFinite_commonFactor {V : Type*} [AddCommGroup V] [Module k V]
    (H : V →ₗ[k] Mat k n) (p : Vec k n) (sym : ∀ h,(H h).IsSymm)
    (low : ∀ h,(H h).rank≤2) (zero : ∀ h,(H h).toBilin' p p=0)
    (a b : V) (ind : LinearIndependent k ![(H a).toBilin' p,(H b).toBilin' p]) :
    ∃ m : Module.Dual k (Vec k n),m p=2 ∧ ∀ h x,(H h).toBilin' x x=(H h).toBilin' p x*m x := by
  let A : V →ₗ[k] Module.Dual k (Vec k n) := {
    toFun h := (H h).toBilin' p
    map_add' h g := by simp
    map_smul' t h := by simp }
  let Q (x : Vec k n) : V →ₗ[k] k := {
    toFun h := (H h).toBilin' x x
    map_add' h g := by simp
    map_smul' t h := by simp }
  change LinearIndependent k ![A a,A b] at ind
  have na : A a≠0 := ind.ne_zero 0
  obtain ⟨m,mp,base⟩ := fiveSingleLineFinite_markedFactor (H a) p (sym a) (low a) (zero a) na
  refine ⟨m,mp,fun h ↦ ?_⟩
  have onOpen (x : Vec k n) (nx : (A a) x≠0) : (Q x) h=(A h) x*m x := by
    let z := (A a x) • b-(A b x) • a
    have nz : A z≠0 := by
      intro bad
      have eq : (A a x) • A b=(A b x) • A a := sub_eq_zero.mp (by simpa only [z,map_sub,map_smul] using bad)
      have prop : ((A a x)⁻¹*A b x) • A a=A b := by
        rw [mul_smul,←eq,smul_smul,inv_mul_cancel₀ nx,one_smul]
      exact (linearIndependent_fin2.mp (LinearIndependent.pair_symm_iff.mp ind)).2 _ prop
    have zx : (A z) x=0 := by simp only [z,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul];ring
    have van (g : V) (ag : A g≠0) (atX : A g x=0) : Q x g=0 := by
      obtain ⟨u,_,fit⟩ := fiveSingleLineFinite_markedFactor (H g) p (sym g) (low g) (zero g) ag
      exact (fit x).trans (by change A g x*u x=0;rw [atX,zero_mul])
    have kernel (g : V) (atX : A g x=0) : Q x g=0 := by
      by_cases ng : A g=0
      · have nsum : A (g+z)≠0 := by simpa only [map_add,ng,zero_add] using nz
        have total := van (g+z) nsum (by simp only [map_add,LinearMap.add_apply,atX,zx,add_zero])
        simpa only [map_add,van z nz zx,add_zero] using total
      exact van g ng atX
    have key := kernel ((A a x) • h-(A h x) • a) (by
      simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul];ring)
    simp only [map_sub,map_smul,smul_eq_mul] at key
    apply mul_left_cancel₀ nx
    have qa : Q x a=A a x*m x := base x
    rw [qa] at key
    linear_combination key
  obtain ⟨e,oe⟩ := (LinearMap.surjective_iff_ne_zero.mpr na) 1
  intro x
  by_cases nx : A a x=0
  · have plus := onOpen (x+e) (by simp [nx,oe])
    have minus := onOpen (x-e) (by simp [nx,oe])
    have one := onOpen e (by simp [oe])
    change (H h).toBilin' (x+e) (x+e)=_ at plus
    change (H h).toBilin' (x-e) (x-e)=_ at minus
    change (H h).toBilin' e e=_ at one
    simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply] at plus minus
    change (H h).toBilin' x x=A h x*m x
    linear_combination (plus+minus)/2-one
  exact onOpen x nx

end DimensionGrowth
