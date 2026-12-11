/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeRationalCoordinate
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalCubicDoubleSpace
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! A cubic vanishing doubly on a codimension-two space has equation
`u²a+uvb+v²c` in linear forms. On a minimal-degree variety the integral
fraction `ua/v` is a linear form `w` in the original coordinates. This
recovers all three minors of the two rows `(u,w,-c)` and `(v,a,w+b)`. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {m n d δ : ℕ}

private theorem binaryForm_coefficients {r : ℕ} (F : Poly k 2) (h : F.IsHomogeneous r) :
    ∃ p : Vec k (r+1), ∀ y : Vec k 2, eval y F=∑ i,p i*y 0^i.val*y 1^(r-i.val) := by
  classical
  let M := (TauCeti.homogeneousMonomialBasis (σ:=Fin 2) (R:=k) r).reindex (TauCeti.finsuppDegreeFinTwoEquiv r)
  have mon (i : Fin (r+1)) : (M i).val=X 0^i.val*X 1^(r-i.val) := by simp [M,X_pow_eq_monomial,monomial_mul_monomial]
  let z : homogeneousSubmodule (Fin 2) k r := ⟨F,h⟩
  refine ⟨fun i ↦ M.repr z i,fun y ↦ ?_⟩
  let ℓ := (aeval (R:=k) y).toLinearMap.comp (homogeneousSubmodule (Fin 2) k r).subtype
  have ev (i) : ℓ (M i)=y 0^i.val*y 1^(r-i.val) := by
    change eval y (M i).val=_
    rw [mon,map_mul,map_pow,map_pow,eval_X,eval_X]
  have repr := congrArg ℓ (M.sum_repr z)
  change ℓ z=_
  simpa only [map_sum,map_smul,ev,smul_eq_mul,mul_assoc] using repr.symm

/-- A binary normal presentation gives five actual linear forms and two
independent normal coordinates in the original ambient space. -/
theorem binaryNormalModel_cubicEquation [Infinite k] {f : ℕ} {F : Poly k n} (M : NormalForms k 2 f)
    (model : M.hasModel F) : ∃ u v a b c : Poly k n,
      u.IsHomogeneous 1 ∧ v.IsHomogeneous 1 ∧ a.IsHomogeneous 1 ∧ b.IsHomogeneous 1 ∧ c.IsHomogeneous 1 ∧
      (∀ s t : k, ∃ x : Vec k n,eval x u=s ∧ eval x v=t) ∧ F=u^2*a+u*v*b+v^2*c := by
  classical
  obtain ⟨L,onto,values⟩ := model
  let ℓ := (LinearMap.fst k (Vec k f) (Vec k 2)).comp L
  let p := (LinearMap.snd k (Vec k f) (Vec k 2)).comp L
  let u := functionalPolynomial ((LinearMap.proj 0).comp p)
  let v := functionalPolynomial ((LinearMap.proj 1).comp p)
  let y (i : Fin f) := functionalPolynomial ((LinearMap.proj i).comp ℓ)
  have U := functionalPolynomial_hom ((LinearMap.proj 0).comp p)
  have V := functionalPolynomial_hom ((LinearMap.proj 1).comp p)
  choose q cq using fun i ↦ binaryForm_coefficients (M.outputs i) (M.quadratic i)
  obtain ⟨g,cg⟩ := binaryForm_coefficients M.residual M.cubic
  let l (j : Fin 3) := ∑ i,C (q i j)*y i
  have h (j) : (l j).IsHomogeneous 1 := (homogeneousSubmodule (Fin n) k 1).sum_mem
    (fun i _ ↦ (functionalPolynomial_hom ((LinearMap.proj i).comp ℓ)).C_mul _)
  refine ⟨u,v,l 2+C (g 3)*u+C (g 2)*v,l 1+C (g 1)*v,l 0+C (g 0)*v,
    U,V,((h 2).add (U.C_mul _)).add (V.C_mul _),(h 1).add (V.C_mul _),(h 0).add (V.C_mul _),?_,?_⟩
  · intro s t
    obtain ⟨x,hx⟩ := onto ((0 : Vec k f),(![s,t] : Vec k 2))
    refine ⟨x,?_,?_⟩ <;> simp [u,v,p,eval_functionalPolynomial,LinearMap.comp_apply,hx]
  · apply MvPolynomial.funext
    intro x
    let z := (L x).2
    have ev (j) : eval x (l j)=∑ i, q i j*(L x).1 i := by
      simp [l,y,ℓ,eval_functionalPolynomial,LinearMap.comp_apply]
    have qval (i) : eval z (M.outputs i)=q i 0*z 1^2+q i 1*z 0*z 1+q i 2*z 0^2 := by
      simpa [Fin.sum_univ_three] using cq i z
    have gval : eval z M.residual=g 0*z 1^3+g 1*z 0*z 1^2+g 2*z 0^2*z 1+g 3*z 0^3 := by
      simpa [Fin.sum_univ_four] using cg z
    rw [values]
    change (∑ i,(L x).1 i*eval z (M.outputs i))+eval z M.residual=_
    simp only [qval,gval,map_add,map_mul,map_pow,eval_C,ev]
    rw [show eval x u=z 0 from eval_functionalPolynomial ..,show eval x v=z 1 from eval_functionalPolynomial ..]
    change _=z 0^2*((∑ i,q i 2*(L x).1 i)+g 3*z 0+g 2*z 1)+
      z 0*z 1*((∑ i,q i 1*(L x).1 i)+g 1*z 1)+z 1^2*((∑ i,q i 0*(L x).1 i)+g 0*z 1)
    simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib]
    simp only [mul_assoc,mul_left_comm,mul_comm]
    ring

/-- Given the double-plane cubic relation, the three minors of a single
linear matrix vanish on the given minimal-degree cone. This includes the
boundary where the fraction defining the extra entry is undefined. -/
theorem minimalDegree_threeScrollMinors [IsAlgClosed k] [CharZero k]
    (I : Ideal (Poly k n)) (pi : IsProjectiveIdeal I) (span : Submodule.span k (zeroLocus k I)=⊤)
    (degree : DimDegree I d δ) (size : d+δ=n) (u v a b c : Poly k n)
    (hu : u.IsHomogeneous 1) (hv : v.IsHomogeneous 1) (ha : a.IsHomogeneous 1)
    (hb : b.IsHomogeneous 1) (hc : c.IsHomogeneous 1) (nv : v∉I) (cubic : u^2*a+u*v*b+v^2*c∈I) :
    ∃ w : Poly k n,w.IsHomogeneous 1 ∧ u*a-v*w∈I ∧ u*(w+b)+v*c∈I ∧ w*(w+b)+a*c∈I := by
  have monic : (u*a)^2-v*(-b)*(u*a)-v^2*(-(a*c))∈I := by
    convert I.mul_mem_left a cubic using 1; ring
  obtain ⟨w,hw,first⟩ := minimalDegree_integralQuadraticFraction I pi span degree size
    v (u*a) (-b) (-(a*c)) hv (hu.mul ha) hb.neg (ha.mul hc).neg nv monic
  have second : u*(w+b)+v*c∈I := by
    apply (pi.2.1.mem_or_mem (x:=v) (y:=_) ?_).resolve_left nv
    convert I.sub_mem cubic (I.mul_mem_left u first) using 1; ring
  have third : w*(w+b)+a*c∈I := by
    apply (pi.2.1.mem_or_mem (x:=v) (y:=_) ?_).resolve_left nv
    convert I.sub_mem (I.mul_mem_left a second) (I.mul_mem_left (w+b) first) using 1; ring
  exact ⟨w,hw,first,second,third⟩

end DimensionGrowth
