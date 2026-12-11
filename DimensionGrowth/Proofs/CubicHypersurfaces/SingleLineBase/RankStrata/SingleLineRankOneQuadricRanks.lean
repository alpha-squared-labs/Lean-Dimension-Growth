/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneQuadricPolars
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourDisplacementRanks
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreKernelPolarRanks
import all DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianWitness
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFanoDimension
import Mathlib.Algebra.MvPolynomial.Funext

/-! The omitted fourth normal coordinate contributes an extra displacement
axis in the rank-one case. On this axis the free quadric y²+xz has rank
three, so its Hessian minor cuts the five-dimensional coefficient space. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineRankOneQuadric
variable {k : Type} [Field k]

private theorem free_witness [Infinite k] [NeZero (2:k)] (F : Poly k 8) (hom : F.IsHomogeneous 3)
    (G : Poly k 4) (hg : G.IsHomogeneous 3) (e : Vec k 8 ≃ₗ[k] Vec k 4 × Vec k 4)
    (form : ∀ h,eval h F=dot (e h).1 (output (e h).2)+eval (e h).2 G) :
    3≤(hessian F (e.symm (![1,0,0,1],0))).rank := by
  let v := e.symm (![1,0,0,1],0)
  let N := (LinearMap.snd k (Vec k 4) (Vec k 4)).comp e.toLinearMap
  let Q : Poly k 4 := X 0^2+X 1*X 2
  have onto : Function.Surjective N := Prod.snd_surjective.comp e.surjective
  have canonical (x : Vec k 8) : eval x F = dot (e.toLinearMap x).1
      ((normal G hg).mapValue (e.toLinearMap x).2)+eval (e.toLinearMap x).2 (normal G hg).residual := by
    rw [normal_value];exact form x
  have pol : polar F v=linearPullback N Q := by
    rw [normalModel_freePolar (normal G hg) e.toLinearMap canonical v (by simp [v])]
    congr 1
    apply MvPolynomial.funext
    intro x
    simp [v,normal,forms,Fin.sum_univ_four,smul_eq_C_mul,Q]
  have hQ : Q.IsHomogeneous 2 := (isHomogeneous_X_pow ..).add ((isHomogeneous_X ..).mul (isHomogeneous_X ..))
  let H := quadricHessian k 4 Q
  let r : Fin 3 → Fin 4 := ![0,1,2]
  have mat : H.submatrix r r=!![2,0,0;0,0,1;0,1,0] := by
    ext i j
    change eval 0 (pderiv (r j) (pderiv (r i) Q))=_
    fin_cases i <;> fin_cases j <;> simp [r,Q,pderiv_X]
    exact map_ofNat (constantCoeff (σ:=Fin 4) (R:=k)) 2
  have det : (H.submatrix r r).det≠0 := by rw [mat,det_fin_three];simp [NeZero.ne (2:k)]
  have rk : 3≤H.rank := by
    simpa only [rank_of_det_ne_zero det,Fintype.card_fin] using H.rank_submatrix_le r r
  change 3≤(hessian F v).rank
  rw [←show quadricHessian k 8 (polar F v)=hessian F v from cubicHessianMap_apply hom v,
    quadricHessian_rank_effective (cubicPolar_homogeneous hom v),pol,
    surjectiveQuotient_effective N onto (fun z ↦ eval_linearPullback N z Q),←quadricHessian_rank_effective hQ]
  exact rk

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
  obtain ⟨t,yt,diff⟩ : ∃ t : Vec k 4,t 1=0 ∧ eval t (polar G (ExceptionalFour.binaryTail u))≠eval x (polar G (ExceptionalFour.binaryTail u))*t 0^2 := by
    by_contra! uniform
    exact miss ⟨_,uniform⟩
  let B := ExceptionalFour.slope G t-t 0^2 • ExceptionalFour.slope G x
  have beta : B (ExceptionalFour.binaryTail u)≠0 := by
    change ExceptionalFour.slope G t (ExceptionalFour.binaryTail u)-t 0^2*ExceptionalFour.slope G x (ExceptionalFour.binaryTail u)≠0
    rw [ExceptionalFour.slope_value,ExceptionalFour.slope_value,mul_comm]
    exact sub_ne_zero.mpr diff
  let T := LinearMap.pi (![n 0,n 1,a 0+(ExceptionalFour.slope G x).comp N,B.comp N] : Fin 4 → Vec k 8 →ₗ[k] k)
  let X := LinearMap.pi (![n 0,n 1,n 2] : Fin 3 → Vec k 8 →ₗ[k] k)
  have xs : Function.Surjective X := by
    intro z
    refine ⟨e.symm (0,![z 0,z 1,z 2,0]),?_⟩
    funext i
    fin_cases i <;> simp [X,n,N,LinearMap.pi_apply]
  have rankX := X.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr xs,finrank_top,finrank_fin_fun,finrank_fin_fun] at rankX
  change 3+finrank k X.ker=8 at rankX
  let w := e.symm (![1,0,0,1],0)
  have inside : w ∈ X.ker := by
    change X w=0
    funext i
    fin_cases i <;> simp [X,n,N,w,LinearMap.pi_apply]
  have high := free_witness F hom G hg e form
  obtain ⟨i,j,nonzero⟩ := (flagFrame_rank_iff_minor (hessian F w) 3).mp high
  let Q := hessianMinorPolynomial F i j
  let Z := {u : Vec k 8 | u∈X.ker ∧ eval u Q=0}
  have cut : dimAtMost Z 4 := subspaceCut_dimension (d:=4) X.ker Q (by omega) (fun _ ↦
    ⟨w,inside,(hessianMinor_eval F i j w).trans_ne nonzero⟩)
  have ts : Function.Surjective T := by
    intro z
    let v : Vec k 4 := ![z 0,z 1,0,0]
    let p := v+((z 3-B v)/B (ExceptionalFour.binaryTail u)) • ExceptionalFour.binaryTail u
    have read : B p=z 3 := by simp [p,div_mul_cancel₀ _ beta]
    refine ⟨e.symm (![z 2-ExceptionalFour.slope G x p,0,0,0],p),?_⟩
    funext i
    fin_cases i <;> simp [T,n,a,N,A,LinearMap.pi_apply,read] <;> simp [p,v,ExceptionalFour.binaryTail]
  have hxRank := hessian_bounds hom G hg e form
  constructor
  · refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=4) (dimAtMost_subset (T:=
      ((T.ker : Set (Vec k 8)) ∪ Z)) ?_ (dimAtMost_union (ExceptionalFour.kernelFour T ts) cut))⟩
    intro h low
    change (hessian F h).rank≤2 at low
    have hy : (e h).2 1=0 := by by_contra ny; have := (hxRank h).1 ny;omega
    have hx : (e h).2 0=0 := by by_contra nx;have := (hxRank h).2 nx;omega
    by_cases tail : (e h).2 2≠0
    · have eq := lowHessian_base_restriction hom G hg e form h hx hy tail low
      have z₀ := eq x rfl
      change _+(e h).1 0*(1:k)^2=0 at z₀
      simp only [one_pow,mul_one] at z₀
      have zt := eq t yt
      refine Or.inl ?_
      change T h=0
      funext i
      fin_cases i
      · exact hx
      · exact hy
      · change (e h).1 0+ExceptionalFour.slope G x (e h).2=0
        rw [ExceptionalFour.slope_value,add_comm];exact z₀
      · change ExceptionalFour.slope G t (e h).2-t 0^2*ExceptionalFour.slope G x (e h).2=0
        rw [ExceptionalFour.slope_value,ExceptionalFour.slope_value]
        linear_combination zt-t 0^2*z₀
    · refine Or.inr ⟨?_,?_⟩
      · change X h=0
        funext i
        fin_cases i <;> first | exact hx | exact hy | exact not_not.mp tail
      · change eval h (hessianMinorPolynomial F i j)=0
        rw [hessianMinor_eval]
        by_contra nz
        have large := (flagFrame_rank_iff_minor (hessian F h) 3).mpr ⟨i,j,nz⟩
        omega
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

end DimensionGrowth.SingleLineRankOneQuadric
