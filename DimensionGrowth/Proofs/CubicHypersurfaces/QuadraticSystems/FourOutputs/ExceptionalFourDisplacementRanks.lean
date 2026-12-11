/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourCriticalDirections
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreDisplacementRanks
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The two geometric displacement tests of the eight-variable opposite
scalar estimate, in an arbitrary geometric frame and with any residual cubic. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.ExceptionalFour
variable {k : Type} [Field k]

private def slope (G : Poly k 4) (t : Vec k 4) : Vec k 4 →ₗ[k] k :=
  dotProductEquiv k (Fin 4) (gradientAt G t)

private theorem slope_value (G : Poly k 4) (t p : Vec k 4) : slope G t p=eval t (polar G p) :=
  by rw [eval_polar_eq_dot_gradient];exact dotProduct_comm (gradientAt G t) p

private theorem kernelFour (L : Vec k 8 →ₗ[k] Vec k 4) (sur : Function.Surjective L) [Infinite k] :
    dimAtMost (L.ker : Set (Vec k 8)) 4 := by
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  exact Or.inr ⟨finrank k L.ker,subspace_affineDim _,by omega⟩

theorem displacementRanks [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    (F : Poly k 8) (hom : F.IsHomogeneous 3) (sing : affineDim (singularCone F)=4)
    (G : Poly k 4) (hg : G.IsHomogeneous 3) (e : Vec k 8 ≃ₗ[k] Vec k 4 × Vec k 4)
    (form : ∀ h,eval h F=dot (e h).1 (output (e h).2)+eval (e h).2 G) :
    codimAtLeast {h | (hessian F h).rank≤2} 4 ∧ codimAtLeast {h | (hessian F h).rank≤4} 1 := by
  classical
  let N := (LinearMap.snd k (Vec k 4) (Vec k 4)).comp e.toLinearMap
  let A := (LinearMap.fst k (Vec k 4) (Vec k 4)).comp e.toLinearMap
  let n (i : Fin 4) := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 4 ↦ k) i).comp N
  let a (i : Fin 4) := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 4 ↦ k) i).comp A
  let x : Vec k 4 := ![1,0,0,0]
  let y : Vec k 4 := ![0,1,0,0]
  obtain ⟨u,miss⟩ := exists_criticalDirection_test F hom sing G hg e form
  obtain ⟨t,yt,diff⟩ : ∃ t : Vec k 4,t 1=0 ∧ eval t (polar G (binaryTail u))≠eval x (polar G (binaryTail u))*t 0^2 := by
    by_contra! uniform
    exact miss ⟨_,uniform⟩
  let B := slope G t-t 0^2 • slope G x
  have beta : B (binaryTail u)≠0 := by
    change slope G t (binaryTail u)-t 0^2*slope G x (binaryTail u)≠0
    rw [slope_value,slope_value,mul_comm]
    exact sub_ne_zero.mpr diff
  let T := LinearMap.pi (![n 0,n 1,a 0+(slope G x).comp N,B.comp N] : Fin 4 → Vec k 8 →ₗ[k] k)
  let X := LinearMap.pi (![n 1,n 2,n 3,a 1+(slope G y).comp N] : Fin 4 → Vec k 8 →ₗ[k] k)
  have nSur : Function.Surjective N := fun v ↦ ⟨e.symm (0,v),by simp [N]⟩
  have xs : Function.Surjective X := by
    intro z
    let p : Vec k 4 := ![0,z 0,z 1,z 2]
    refine ⟨e.symm (![0,z 3-slope G y p,0,0],p),?_⟩
    funext i
    fin_cases i <;> simp [X,n,a,N,A,p,LinearMap.pi_apply]
  have ts : Function.Surjective T := by
    intro z
    let v : Vec k 4 := ![z 0,z 1,0,0]
    let p := v+((z 3-B v)/B (binaryTail u)) • binaryTail u
    have read : B p=z 3 := by simp [p,div_mul_cancel₀ _ beta]
    refine ⟨e.symm (![z 2-slope G x p,0,0,0],p),?_⟩
    funext i
    fin_cases i <;> simp [T,n,a,N,A,LinearMap.pi_apply,read] <;> simp [p,v,binaryTail]
  have hxRank := hessian_bounds hom G hg e form
  constructor
  · refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=4) (dimAtMost_subset (T:=
      (N.ker : Set (Vec k 8)) ∪ ((T.ker : Set _) ∪ (X.ker : Set _))) ?_
      (dimAtMost_union (kernelFour N nSur) (dimAtMost_union (kernelFour T ts) (kernelFour X xs))))⟩
    intro h low
    change (hessian F h).rank≤2 at low
    have hy : (e h).2 1=0 := by by_contra ny; have := (hxRank h).1 ny;omega
    by_cases tail : (e h).2 2≠0 ∨ (e h).2 3≠0
    · have hx : (e h).2 0=0 := by by_contra nx;have := (hxRank h).2 nx tail;omega
      have eq := lowHessian_base_restriction hom G hg e form h hx hy tail low
      have z₀ := eq x rfl
      change _+(e h).1 0*(1:k)^2=0 at z₀
      simp only [one_pow,mul_one] at z₀
      have zt := eq t yt
      refine Or.inr (Or.inl ?_)
      change T h=0
      funext i
      fin_cases i
      · exact hx
      · exact hy
      · change (e h).1 0+slope G x (e h).2=0
        rw [slope_value,add_comm];exact z₀
      · change slope G t (e h).2-t 0^2*slope G x (e h).2=0
        rw [slope_value,slope_value]
        linear_combination zt-t 0^2*z₀
    push Not at tail
    by_cases hx : (e h).2 0=0
    · exact Or.inl (show N h=0 from funext fun i ↦ by fin_cases i <;> first | exact hx | exact hy | exact tail.1 | exact tail.2)
    refine Or.inr (Or.inr ?_)
    have d : jacobian (forms k) (e h).2≠0 := by
      intro zero
      exact mul_ne_zero (NeZero.ne (2:k)) hx (by simpa [jacobian_eq] using congrArg (fun J : Mat k 4 ↦ J 0 0) zero)
    have ker : y∈(jacobian (forms k) (e h).2).mulVecLin.ker := by
      change jacobian (forms k) (e h).2 *ᵥ y=0
      funext i;fin_cases i <;> simp [jacobian_eq,y,hy,tail.1,tail.2,mulVec,dotProduct,Fin.sum_univ_four]
    have eq := normalModel_lowHessian_restriction (normal G hg) F hom e
      (fun v ↦ by rw [normal_value];exact form v) h d low y ker
    rw [normal_value] at eq
    change X h=0
    funext i
    fin_cases i
    · exact hy
    · exact tail.1
    · exact tail.2
    · change (e h).1 1+slope G y (e h).2=0
      rw [slope_value,add_comm]
      simpa [y,normal,dot,output,Fin.sum_univ_four] using eq
  · have nz : n 1≠0 := by
      intro eq
      have bad := LinearMap.congr_fun eq (e.symm (0,y))
      simp [n,N,y] at bad
    have rank := Module.Dual.finrank_ker_add_one_of_ne_zero nz
    rw [finrank_fin_fun] at rank
    refine Or.inr ⟨by decide,(affineDim_mono (T:=((n 1).ker : Set _)) ?_).trans ?_⟩
    · intro h low
      change (hessian F h).rank≤4 at low
      change (e h).2 1=0
      by_contra ny;have := (hxRank h).1 ny;omega
    · rw [subspace_affineDim,show finrank k (n 1).ker=7 by omega]

end DimensionGrowth.ExceptionalFour
