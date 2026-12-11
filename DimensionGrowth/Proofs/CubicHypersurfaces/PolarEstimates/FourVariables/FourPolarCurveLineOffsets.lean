/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarKernelSections
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.ConicCentreProjection
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicPhase
import all DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import TauCeti.Algebra.MvPolynomial.Degrees

/-! An exceptional ternary offset for a specified line at infinity satisfies
a polynomial equation of degree at most three. The two linear constraints on
an endpoint come from the actual cubic and its translate. -/

public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] [Infinite k] [NeZero (2:k)] [NeZero (3:k)] {n s : ℕ}

/-- The first three homogeneous coefficients on an affine line contained
in a cubic, including its value at infinity. -/
theorem fourPolar_cubicLineCoefficients {F : Poly k n} (hom : F.IsHomogeneous 3)
    (x v : Vec k n) (line : ∀ t : k,eval (x+t • v) F=0) :
    v ⬝ᵥ gradientAt F x=0 ∧ x ⬝ᵥ gradientAt F v=0 ∧ eval v F=0 := by
  let P := Polynomial.C (eval x F)+Polynomial.monomial 3 (eval v F)+
    Polynomial.monomial 1 (v ⬝ᵥ gradientAt F x)+Polynomial.monomial 2 (x ⬝ᵥ gradientAt F v)
  have zero : P=0 := Polynomial.funext (fun t ↦ by
    have eq := cubicResidue_addPolars hom x (t • v)
    simp only [hom.eval_smul,eval_polar_eq_dot_gradient,cubicGradient_smul hom] at eq
    rw [line] at eq
    change 0=eval x F+t^3*eval v F+(t • v) ⬝ᵥ gradientAt F x+x ⬝ᵥ (t^2 • gradientAt F v) at eq
    rw [smul_dotProduct,dotProduct_smul] at eq
    simp only [P,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_C,Polynomial.eval_zero]
    change _ = 0
    change 0 = eval x F+t^3*eval v F+t*(v ⬝ᵥ gradientAt F x)+t^2*(x ⬝ᵥ gradientAt F v) at eq
    linear_combination -eq)
  have coeff (i : ℕ) := congrArg (fun g : Polynomial k ↦ g.coeff i) zero
  exact ⟨by simpa [P,Polynomial.coeff_monomial] using coeff 1,
    by simpa [P,Polynomial.coeff_monomial] using coeff 2,
    by simpa [P,Polynomial.coeff_monomial] using coeff 3⟩

/-- For endpoints on the same line after translation the center of the line
satisfies two affine linear equations, whose homogeneous parts are the
gradients of the cubic and of its displacement polar at infinity. -/
theorem fourPolar_endpointLineConstraints {F : Poly k n} (hom : F.IsHomogeneous 3)
    (x h v : Vec k n) (both : ∀ t : k,eval (x+t • v) F=0 ∧ eval (x+t • v+h) F=0) :
    eval v F=0 ∧ eval v (polar F h)=0 ∧ x ⬝ᵥ gradientAt F v=0 ∧
    x ⬝ᵥ gradientAt (polar F h) v=-(v ⬝ᵥ gradientAt F h) := by
  obtain ⟨first,second,top⟩ := fourPolar_cubicLineCoefficients hom x v (fun t ↦ (both t).1)
  obtain ⟨shift₁,shift₂,_⟩ := fourPolar_cubicLineCoefficients hom (h+x) v (fun t ↦ by
    rw [add_assoc,add_comm h];exact (both t).2)
  rw [add_dotProduct,second,add_zero] at shift₂
  refine ⟨top,(eval_polar_eq_dot_gradient ..).trans shift₂,second,?_⟩
  rw [cubicGradient_add hom,dotProduct_add,dotProduct_add,first,add_zero] at shift₁
  have mixed := secondPolarValue hom v x h
  rw [eval_polar_eq_dot_gradient,cubicHessian_mul_swap hom v h] at mixed
  change x ⬝ᵥ gradientAt (polar F h) v=x ⬝ᵥ hessian F h *ᵥ v at mixed
  rw [mixed,(hessian_isSymm ..).dotProduct_mulVec_comm]
  exact eq_neg_of_add_eq_zero_left ((add_comm ..).trans shift₁)

/-- A coordinate section on which the two tangent equations have full rank
has one candidate line per offset. The absence of a linear space of ambient
codimension two produces a nonzero cubic test for these candidates. -/
theorem fourPolar_lineOffsetPolynomial {F : Poly k (3+s)} (hom : F.IsHomogeneous 3)
    (noSpace : ∀ U : Submodule k (Vec k (3+s)),finrank k U=s+1 → ∃ w∈U,eval w F≠0)
    (A : Vec k 3 →ₗ[k] Vec k 2) (D : Vec k s →ₗ[k] Vec k 2) (c : Vec k 2)
    (onto : Function.Surjective A) (v : Vec k 3) (nv : v≠0) (kill : A v=0) :
    ∃ P : Poly k s,P≠0 ∧ P.totalDegree≤3 ∧
      ∀ z : Vec k s, (∃ x : Vec k 3,A x+D z=c ∧ ∀ t : k,eval (Fin.append (x+t • v) z) F=0) →
        eval z P=0 := by
  let first : Vec k (3+s) →ₗ[k] Vec k 3 := LinearMap.funLeft _ _ (Fin.castAdd s)
  let last : Vec k (3+s) →ₗ[k] Vec k s := LinearMap.funLeft _ _ (Fin.natAdd 3)
  let L := A.comp first+D.comp last
  have head (x : Vec k 3) (z : Vec k s) : first (Fin.append x z)=x := funext fun i ↦ Fin.append_left ..
  have tail (x : Vec k 3) (z : Vec k s) : last (Fin.append x z)=z := funext fun i ↦ Fin.append_right ..
  have onPair (x : Vec k 3) (z : Vec k s) : L (Fin.append x z)=A x+D z := by
    change A (first _)+D (last _)=_;rw [head,tail]
  have sur : Function.Surjective L := by
    intro y
    obtain ⟨x,hx⟩ := onto y
    exact ⟨Fin.append x 0,by rw [onPair,hx,map_zero,add_zero]⟩
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  obtain ⟨w,hw,nw⟩ := noSpace L.ker (by omega)
  obtain ⟨p,atC,nonzero⟩ : ∃ p,L p=c ∧ eval p F≠0 := by
    obtain ⟨a,ha⟩ := sur c
    by_contra! all
    exact nw (fourPolar_cubicLineCoefficients hom a w (fun t ↦ all _ (by
      rw [map_add,map_smul,show L w=0 from hw,smul_zero,add_zero,ha]))).2.2
  obtain ⟨J,right⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let Z := J.comp D
  let z₀ := last p
  let x₀ := first p
  let x (z : Vec k s) := x₀+Z z₀-Z z
  let terms (i : Fin 3) := C ((x₀+Z z₀) i)-functionalPolynomial ((LinearMap.proj i).comp Z)
  let G : Fin (3+s) → Poly k s := Fin.append terms X
  let P := aeval G F
  have Gdeg (i) : (G i).totalDegree≤1 := by
    cases i using Fin.addCases with
    | left j =>
      rw [show G (j.castAdd s)=terms j from Fin.append_left ..]
      exact (totalDegree_sub ..).trans (max_le ((totalDegree_C _).le.trans (by decide)) (functionalPolynomial_hom _).totalDegree_le)
    | right j => rw [show G (j.natAdd 3)=X j from Fin.append_right ..];simp
  have value (z) : eval z P=eval (Fin.append (x z) z) F := by
    change aeval (R:=k) z (aeval G F)=_
    rw [comp_aeval_apply,aeval_eq_eval]
    congr 2
    funext i
    cases i using Fin.addCases with
    | left j => simp [G,terms,x,eval_functionalPolynomial]
    | right j => simp [G,-Fin.natAdd_eq_addNat]
  have eq₀ : Fin.append x₀ z₀=p := @Fin.append_castAdd_natAdd 3 s k p
  have base : A x₀+D z₀=c := (onPair x₀ z₀).symm.trans (eq₀ ▸ atC)
  have inside (z) : A (x z)+D z=c := by
    simp only [x,map_sub,map_add,show ∀ z, A (Z z)=D z from fun t ↦ DFunLike.congr_fun right (D t)]
    simpa only [sub_add_cancel] using base
  have width := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at width
  have ker : k ∙ v=A.ker := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr kill)
    (by rw [finrank_span_singleton nv];omega)
  refine ⟨P,fun zero ↦ nonzero (by simpa only [P,x,add_sub_cancel_right,eq₀,zero,map_zero] using
    (value z₀).symm), (totalDegree_aeval_le (D:=1) F (fun i _ ↦ Gdeg i)).trans
      ((mul_one _).le.trans hom.totalDegree_le),?_⟩
  rintro z ⟨y,hy,line⟩
  have eq : A (x z)=A y := add_right_cancel ((inside z).trans hy.symm)
  have mem : x z-y∈k ∙ v := ker ▸ (show x z-y∈A.ker from by change A (x z-y)=0;rw [map_sub,eq,sub_self])
  obtain ⟨t,diff⟩ := Submodule.mem_span_singleton.mp mem
  rw [value,show x z=y+t • v by rw [diff];abel]
  exact line t

end DimensionGrowth
