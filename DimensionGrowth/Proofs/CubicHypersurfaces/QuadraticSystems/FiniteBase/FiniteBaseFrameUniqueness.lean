/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseNormalFramePivots
import Mathlib.Algebra.MvPolynomial.Funext

/-! The normalized entries of a rational adapted frame form a finite
incidence fibre. With the pivot columns fixed, its normal kernel
determines the frame, the quadratic outputs, and the residual cubic. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {f t n : ℕ}

def frameNormalMap (A : Matrix (Fin (f+t)) (Fin n) k) : Vec k n →ₗ[k] Vec k t :=
  (A.submatrix (Fin.natAdd f) id).mulVecLin

private def frameTangentMap (A : Matrix (Fin (f+t)) (Fin n) k) : Vec k n →ₗ[k] Vec k f :=
  (A.submatrix (Fin.castAdd t) id).mulVecLin

private theorem pivotColumns (A : Matrix (Fin (f+t)) (Fin n) k) (u : Fin t → Fin n)
    (v : Fin f → Fin n) (pivot : normalFramePivot A u v) :
    (∀ j,frameNormalMap A (Pi.single (u j) 1)=Pi.single j 1) ∧
    (∀ j,frameTangentMap A (Pi.single (u j) 1)=0) ∧
    (∀ j,frameTangentMap A (Pi.single (v j) 1)=Pi.single j 1) := by
  have entry {s : ℕ} (e : Fin s → Fin (f+t)) (j : Fin n) (i : Fin s) :
      ((A.submatrix e id).mulVecLin (Pi.single j 1)) i=A (e i) j := dotProduct_single_one _ j
  refine ⟨fun j ↦ funext (fun i ↦ ?_),fun j ↦ funext (fun i ↦ ?_),fun j ↦ funext (fun i ↦ ?_)⟩
  · rw [frameNormalMap,entry,pivot.1]
    simp [Matrix.one_apply,Pi.single_apply,eq_comm]
  · exact (entry _ _ _).trans (pivot.2.1 i j)
  · rw [frameTangentMap,entry,pivot.2.2]
    simp [Matrix.one_apply,Pi.single_apply,eq_comm]

private theorem normalizedPhase_unique [Infinite k]
    (N : Vec k n →ₗ[k] Vec k t) (a b : Vec k n →ₗ[k] Vec k f)
    (sectionN : Vec k t → Vec k n) (normal : ∀ z,N (sectionN z)=z)
    (az : ∀ z,a (sectionN z)=0) (bz : ∀ z,b (sectionN z)=0)
    (s : Fin f → Vec k n) (ns : ∀ i,N (s i)=0)
    (as' : ∀ i,a (s i)=Pi.single i 1) (bs : ∀ i,b (s i)=Pi.single i 1)
    (Q H : Fin f → Poly k t) (G J : Poly k t) (ind : LinearIndependent k Q)
    (eq : ∀ x,dot (a x) (fun i ↦ eval (N x) (Q i))+eval (N x) G =
      dot (b x) (fun i ↦ eval (N x) (H i))+eval (N x) J) :
    a=b ∧ Q=H ∧ G=J := by
  have residual : G=J := MvPolynomial.funext fun z ↦ by
    simpa only [normal,az,bz,dot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add] using eq (sectionN z)
  have outputs : Q=H := funext fun i ↦ MvPolynomial.funext fun z ↦ by
    have h := eq (s i+sectionN z)
    simp only [map_add,ns,normal,zero_add,as',bs,az,bz,add_zero,residual,add_left_inj] at h
    simpa [dot,Pi.single_apply,ite_mul] using h
  refine ⟨?_,outputs,residual⟩
  apply LinearMap.ext
  intro x
  let y := x-sectionN (N x)
  have yn : N y=0 := by simp [y,normal]
  have ya : a y=a x := by simp [y,az]
  have yb : b y=b x := by simp [y,bz]
  let h := a x-b x
  have vanish : ∑ i,h i • Q i=0 := MvPolynomial.funext fun z ↦ by
    have relation := eq (y+sectionN z)
    simp only [map_add,yn,zero_add,normal,ya,yb,az,bz,add_zero,←outputs,←residual,add_left_inj] at relation
    change dot (a x) (fun i ↦ eval z (Q i)) = dot (b x) (fun i ↦ eval z (Q i)) at relation
    simp only [map_sum,smul_eq_C_mul,map_mul,eval_C,h,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,map_zero]
    exact sub_eq_zero.mpr relation
  exact sub_eq_zero.mp (funext fun i ↦ Fintype.linearIndependent_iff.mp ind h vanish i)

/-- Fix the normal and tangent pivot columns of two presentations of
the same cubic. If their normal kernels coincide, all matrix entries and
all polynomial coefficients coincide. The normal entries of the tangent
pivot columns are unrestricted. -/
theorem normalFramePivot_unique [Infinite k] (A B : Matrix (Fin (f+t)) (Fin n) k)
    (u : Fin t → Fin n) (v : Fin f → Fin n) (pa : normalFramePivot A u v) (pb : normalFramePivot B u v)
    (Q H : Fin f → Poly k t) (G J : Poly k t) (ind : LinearIndependent k Q)
    (ker : (frameNormalMap A).ker=(frameNormalMap B).ker)
    (equal : normalFramePolynomial A Q G=normalFramePolynomial B H J) :
    A=B ∧ Q=H ∧ G=J := by
  let U (z : Vec k t) : Vec k n := ∑ i,z i • Pi.single (u i) 1
  obtain ⟨an,aa,av⟩ := pivotColumns A u v pa
  obtain ⟨bn,ba,bv⟩ := pivotColumns B u v pb
  have split (N : Vec k n →ₗ[k] Vec k t) (piv : ∀ i,N (Pi.single (u i) 1)=Pi.single i 1) (z : Vec k t) :
      N (U z)=z := by
    funext j
    simp [U,piv,Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  have zero (a : Vec k n →ₗ[k] Vec k f) (piv : ∀ i,a (Pi.single (u i) 1)=0) (z : Vec k t) :
      a (U z)=0 := by simp [U,piv]
  have same : frameNormalMap A=frameNormalMap B := by
    apply LinearMap.ext
    intro x
    have hit : x-U (frameNormalMap A x)∈(frameNormalMap A).ker := by
      rw [LinearMap.mem_ker,map_sub,split _ an,sub_self]
    rw [ker,LinearMap.mem_ker,map_sub,split _ bn,sub_eq_zero] at hit
    exact hit.symm
  let s (i : Fin f) := Pi.single (v i) 1-U (frameNormalMap A (Pi.single (v i) 1))
  have normal (i) : frameNormalMap A (s i)=0 := by simp [s,split _ an]
  have ash (i) : frameTangentMap A (s i)=Pi.single i 1 := by simp [s,zero _ aa,av]
  have bsh (i) : frameTangentMap B (s i)=Pi.single i 1 := by simp [s,zero _ ba,bv]
  have phase (x) := congrArg (eval x) equal
  simp only [normalFramePolynomial_eval] at phase
  change ∀ x, dot (frameTangentMap A x) (fun i ↦ eval (frameNormalMap A x) (Q i))+eval (frameNormalMap A x) G =
    dot (frameTangentMap B x) (fun i ↦ eval (frameNormalMap B x) (H i))+eval (frameNormalMap B x) J at phase
  rw [←same] at phase
  obtain ⟨tan,out,res⟩ := normalizedPhase_unique _ _ _ U (split _ an) (zero _ aa) (zero _ ba)
    s normal ash bsh Q H G J ind phase
  refine ⟨?_,out,res⟩
  ext i j
  cases i using Fin.addCases with
  | left i => simpa [frameTangentMap,Matrix.mulVec,dotProduct_single_one] using congrFun (DFunLike.congr_fun tan (Pi.single j 1)) i
  | right i => simpa [frameNormalMap,Matrix.mulVec,dotProduct_single_one] using congrFun (DFunLike.congr_fun same (Pi.single j 1)) i

end DimensionGrowth
