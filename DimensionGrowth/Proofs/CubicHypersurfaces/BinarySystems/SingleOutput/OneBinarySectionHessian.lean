/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankFourHessianCentres
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! A nondegenerate binary tangent cone at a ternary section node
produces a nonsingular three-dimensional Hessian minor inside the
same hyperplane. The argument works in every odd characteristic. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [NeZero (2:k)] {n : ℕ}

private theorem binary_orthogonal_pair (Q : Mat k 2) (sym : Q.IsSymm) (det : Q.det≠0) :
    ∃ x y : Vec k 2, x ⬝ᵥ Q *ᵥ x≠0 ∧ y ⬝ᵥ Q *ᵥ y≠0 ∧ x ⬝ᵥ Q *ᵥ y=0 := by
  classical
  let := invertibleOfNonzero (NeZero.ne (2:k))
  have sy : LinearMap.IsSymm Q.toBilin' := ⟨fun x y ↦ by
    simp only [Matrix.toBilin'_apply',RingHom.id_apply];exact sym.dotProduct_mulVec_comm⟩
  obtain ⟨b,orth⟩ : ∃ b : Basis (Fin 2) k (Vec k 2),Q.toBilin'.IsOrthoᵢ b := by
    have ex := LinearMap.BilinForm.exists_orthogonal_basis sy
    rwa [show finrank k (Fin 2 → k)=2 from finrank_fin_fun k] at ex
  let M : Mat k 2 := Matrix.of fun i j ↦ b j i
  have unit : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr b.linearIndependent)
  let w (i : Fin 2) := b i ⬝ᵥ Q *ᵥ b i
  have diag : Mᵀ*Q*M=diagonal w := by
    ext i j
    rw [Matrix.mul_assoc]
    change b i ⬝ᵥ Q *ᵥ b j=_
    rw [diagonal_apply]
    split_ifs with ij
    · subst j;rfl
    · rw [←Matrix.toBilin'_apply'];exact orth ij
  have both := congrArg Matrix.det diag
  rw [det_mul,det_mul,det_transpose,det_diagonal,Fin.prod_univ_two] at both
  have nz := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp unit)
  have pair : w 0*w 1≠0 := both ▸ mul_ne_zero (mul_ne_zero nz det) nz
  refine ⟨b 0,b 1,left_ne_zero_of_mul pair,right_ne_zero_of_mul pair,?_⟩
  rw [←Matrix.toBilin'_apply'];exact orth (by decide : (0:Fin 2)≠1)

theorem oneBinaryOutput_sectionHessianTriple {F : Poly k n} (hom : F.IsHomogeneous 3)
    {E S H : Submodule k (Vec k n)} (binary : oneBinaryOutput F E S H) :
    ∃ (h : H) (v : Fin 3 → H), (Matrix.of fun i j ↦ (v i).val ⬝ᵥ hessian F h.val *ᵥ (v j).val).det≠0 := by
  obtain ⟨_,sh,_,L,f,Q,onto,active,sym,det,ker,_,output⟩ := binary
  obtain ⟨s,fs⟩ : ∃ s : S,f s≠0 := by by_contra! zero;exact active (LinearMap.ext zero)
  let s' : H := ⟨s.val,sh s.property⟩
  have zero : L s'=0 := (ker s').mpr s.property
  obtain ⟨x,y,xx,yy,xy⟩ := binary_orthogonal_pair Q sym det
  obtain ⟨u,ux⟩ := onto x
  obtain ⟨v,vy⟩ := onto y
  let T (p a b : H) := a.val ⬝ᵥ hessian F p.val *ᵥ b.val
  have polar (a b : H) : T s' a b=(2*f s)*(L a ⬝ᵥ Q *ᵥ L b) :=
    binaryOutput_polarPair hom L f Q sym output s a b
  have swap (p a b : H) : T p a b=T a p b := cubicHessian_triple_swap hom p.val a.val b.val
  have flip (p a b : H) : T p a b=T p b a := (hessian_isSymm F p.val).dotProduct_mulVec_comm
  have add (a b c d : H) : T (a+b) c d=T a c d+T b c d := by
    simp only [T,Submodule.coe_add,←cubicHessianMap_apply hom,map_add,add_mulVec,dotProduct_add]
  have mult := mul_ne_zero (NeZero.ne (2:k)) fs
  have dead (a : H) : T s' s' a=0 := by rw [polar,zero,zero_dotProduct,mul_zero]
  have pair : T u s' u≠0 := by rw [swap,polar,ux];exact mul_ne_zero mult xx
  have perp : T u s' v=0 := by rw [swap,polar,ux,vy,xy,mul_zero]
  have grow : T s' v v≠0 := by rw [polar,vy];exact mul_ne_zero mult yy
  obtain ⟨h,nul,pivot,orth,axis⟩ : ∃ h : H,T h s' s'=0 ∧ T h s' u≠0 ∧ T h s' v=0 ∧ T h v v≠0 := by
    have nul : T u s' s'=0 := (swap ..).trans ((flip ..).trans (dead u))
    by_cases good : T u v v≠0
    · exact ⟨u,nul,pair,perp,good⟩
    refine ⟨u+s',?_,?_,?_,?_⟩ <;> rw [add]
    · rw [nul,dead,zero_add]
    · rwa [dead,add_zero]
    · rw [dead,perp,zero_add]
    · rwa [not_ne_iff.mp good,zero_add]
  let basis : Fin 3 → H := ![s',u,v]
  let M : Mat k 3 := Matrix.of fun i j ↦ T h (basis i) (basis j)
  refine ⟨h,basis,?_⟩
  change M.det≠0
  have z₀ : M 0 0=0 := nul
  have z₂ : M 0 2=0 := orth
  have z₂' : M 2 0=0 := (flip ..).trans orth
  have c : M 1 0=M 0 1 := flip ..
  have val : M.det= -(M 0 1)^2*M 2 2 := by rw [det_fin_three,z₀,z₂,z₂',c];ring
  rw [val]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 pivot)) axis

end DimensionGrowth
