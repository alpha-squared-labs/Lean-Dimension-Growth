/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import Mathlib.Algebra.MvPolynomial.Funext

/-! A seven-coordinate section retains the three outputs x², xy and
xz and all four normal coordinates. Its Hessian is nonsingular when
x and the second derivative of the residual along the radical are nonzero. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]

private theorem axis_hessian_witness {G : Poly k 4} (hom : G.IsHomogeneous 3)
    (smooth : Pi.single 0 1∉singularCone G) : ∃ z : Vec k 4,z 1≠0 ∧ hessian G z 0 0≠0 := by
  let e : Vec k 4 := Pi.single 0 1
  let a := (hessian G e)*ᵥe
  have na : a≠0 := fun h ↦ smooth ((cubicHessian_self_zero_iff hom e).mp h)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp na
  have diag (z : Vec k 4) : hessian G z 0 0=z ⬝ᵥ a := by
    simpa [e,a] using cubicHessian_triple_swap hom z e e
  by_cases h : a 1=0
  · have neq : i≠1 := fun eq ↦ hi (eq ▸ h)
    refine ⟨Pi.single 1 1+Pi.single i 1,by simp [Pi.single_eq_of_ne neq.symm],?_⟩
    simpa [diag,add_dotProduct,h] using hi
  · exact ⟨Pi.single 1 1,by simp,by simpa [diag] using h⟩

private def sectionMixed : Poly k 7 := X 4*X 1^2+X 5*X 1*X 2+X 6*X 1*X 3

private def sectionNormal : Vec k 7 →ₗ[k] Vec k 4 := LinearMap.funLeft k k (Fin.castAdd 3)

omit [CharZero k] in
private theorem mixedHessian (z : Vec k 4) (v : Vec k 7) :
    hessian sectionMixed (Fin.append z (0 : Vec k 3)) *ᵥ v =
      ![0,2*z 1*v 4+z 2*v 5+z 3*v 6,z 1*v 5,z 1*v 6,
        2*z 1*v 1,z 2*v 1+z 1*v 2,z 3*v 1+z 1*v 3] := by
  funext i
  fin_cases i <;>
    simp [hessian,sectionMixed,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
      pderiv_X,pow_two,Fin.append,Fin.addCases,Fin.castLT] <;> ring_nf
  simp

set_option maxHeartbeats 1000000 in
private theorem sectionHessian_rank {G : Poly k 4} (cubic : G.IsHomogeneous 3)
    {z : Vec k 4} (nx : z 1≠0) (nz : hessian G z 0 0≠0) :
    (hessian (sectionMixed+linearPullback sectionNormal G) (Fin.append z (0 : Vec k 3))).rank=7 := by
  let p := Fin.append z (0 : Vec k 3)
  let N := sectionNormal (k:=k)
  let Q := hessian (sectionMixed+linearPullback N G) p
  have np : N p=z := funext (Fin.append_left _ _)
  have sum : Q=hessian sectionMixed p+hessian (linearPullback N G) p := by
    ext i j
    simp [Q,hessian]
  have inj : Function.Injective Q.mulVecLin := (injective_iff_map_eq_zero _).mpr fun v vanish ↦ by
    let d := hessian G z *ᵥ (N v)
    have r (i : Fin 7) : (hessian sectionMixed p *ᵥ v) i+(N (Pi.single i 1)) ⬝ᵥ d=0 := by
      have eq : (Pi.single i 1) ⬝ᵥ (Q*ᵥv)=0 := by rw [show Q*ᵥv=0 from vanish,dotProduct_zero]
      rw [sum,add_mulVec,dotProduct_add,single_dotProduct,cubicHessian_linearPullback N cubic,
        ←mulVec_mulVec,←mulVec_mulVec,Matrix.dotProduct_mulVec,vecMul_transpose,
        LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,np] at eq
      simpa [d] using eq
    have inNormal (j : Fin 4) : N (Pi.single (j.castAdd 3) 1)=Pi.single j 1 := by
      funext l
      simp [N,sectionNormal,Pi.single_apply,(Fin.castAdd_injective 4 3).eq_iff]
    have inFree (j : Fin 3) : N (Pi.single (j.natAdd 4) 1)=0 := by
      funext l
      have ne : l.castAdd 3≠j.natAdd 4 := fun eq ↦ by
        have h := congrArg Fin.val eq
        change l.val=4+j.val at h
        omega
      simp [N,sectionNormal,ne]
    have readN (j : Fin 4) : (hessian sectionMixed p*ᵥv) (j.castAdd 3)+d j=0 := by
      simpa [inNormal] using r (j.castAdd 3)
    have readA (j : Fin 3) : (hessian sectionMixed p*ᵥv) (j.natAdd 4)=0 := by
      simpa [inFree] using r (j.natAdd 4)
    simp only [p,mixedHessian] at readA readN
    have v1 : v 1=0 := (mul_eq_zero.mp (show 2*z 1*v 1=0 from readA 0)).resolve_left (mul_ne_zero (by norm_num) nx)
    have v2 : v 2=0 := (mul_eq_zero.mp (by simpa [v1] using readA 1 : z 1*v 2=0)).resolve_left nx
    have v3 : v 3=0 := (mul_eq_zero.mp (by simpa [v1] using readA 2 : z 1*v 3=0)).resolve_left nx
    have nv : N v=v 0 • Pi.single 0 1 := by
      funext j
      fin_cases j <;> simp [N,sectionNormal,v1,v2,v3]
    have d0 : d 0=0 := by simpa using readN 0
    change (hessian G z*ᵥ(N v)) 0=0 at d0
    rw [nv,mulVec_smul,mulVec_single_one] at d0
    have v0 : v 0=0 := (mul_eq_zero.mp d0).resolve_right nz
    have dz : d=0 := by simp [d,nv,v0]
    have v5 : v 5=0 := (mul_eq_zero.mp (by simpa [dz] using readN 2 : z 1*v 5=0)).resolve_left nx
    have v6 : v 6=0 := (mul_eq_zero.mp (by simpa [dz] using readN 3 : z 1*v 6=0)).resolve_left nx
    have v4 : v 4=0 := (mul_eq_zero.mp (by simpa [dz,v5,v6] using readN 1 : 2*z 1*v 4=0)).resolve_left (mul_ne_zero (by norm_num) nx)
    funext i
    fin_cases i <;> assumption
  exact (finrank_range_mulVecLin Q).symm.trans ((LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun k))

private def sectionFree : Vec k 7 →ₗ[k] Vec k 5 :=
  let r (i : Fin 7) := LinearMap.proj (R:=k) (φ:=fun _ : Fin 7 ↦ k) i
  LinearMap.pi ![r 4,r 5,0,r 6,0]

omit [CharZero k] in
private theorem sectionMixed_eval (x : Vec k 7) :
    dot (sectionFree x) (ternarySquareCentreMap (Fin.tail (sectionNormal x)))=eval x sectionMixed := by
  simp only [dot,Fin.sum_univ_succ,Fin.sum_univ_zero,sectionMixed,map_add,map_mul,map_pow,eval_X]
  change x 4*(x 1)^2+(x 5*(x 1*x 2)+(0*(x 2)^2+(x 6*(x 3*x 1)+(0*(x 3*x 2)+0))))=_
  ring

omit [CharZero k] in
private theorem rank_section_le {n : ℕ} (A : Matrix (Fin n) (Fin 7) k) (H : Mat k n) :
    (Aᵀ*(H*A)).rank≤H.rank := (rank_mul_le_right Aᵀ (H*A)).trans (rank_mul_le_left H A)

set_option maxHeartbeats 1000000 in
/-- A section in the original presentation has seven independent Hessian
columns at a geometric point. The residual cubic and the original vertex
dimension are unrestricted. -/
theorem fiveSingleLineRadicalModel_sevenHessian {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (model : fiveSingleLineRadicalModel F) :
    ∃ x,7≤(hessian F x).rank := by
  obtain ⟨G,cubic,smooth,L,sur,form⟩ := model
  obtain ⟨z,nx,nz⟩ := axis_hessian_witness cubic smooth
  obtain ⟨R,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  let S : Vec k 7 →ₗ[k] Vec k n := R.comp (sectionFree.prod sectionNormal)
  have frame (x : Vec k 7) : L (S x)=(sectionFree x,sectionNormal x) :=
    DFunLike.congr_fun right (sectionFree x,sectionNormal x)
  have eq : linearPullback S F=sectionMixed+linearPullback sectionNormal G := by
    apply MvPolynomial.funext
    intro x
    rw [eval_linearPullback,form,frame,map_add,eval_linearPullback]
    exact congrArg (·+eval (sectionNormal x) G) (sectionMixed_eval x)
  let p := Fin.append z (0 : Vec k 3)
  have rank : (hessian (sectionMixed+linearPullback sectionNormal G) p).rank=7 := sectionHessian_rank cubic nx nz
  rw [←eq,cubicHessian_linearPullback S hom] at rank
  exact ⟨S p,rank.symm.le.trans (rank_section_le S.toMatrix' (hessian F (S p)))⟩

end DimensionGrowth
