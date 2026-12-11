/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SpaceCubicQuadrics
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.SpaceCurveBoxCount
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A nonplanar cubic with seven rational points has a singular plane
image under every degree-preserving projection of the indicated form.
The two quadratic relations eliminate the fourth coordinate. Their
linear parts meet in a rational point, and a geometric lift at this
point makes both quadratic parts vanish there. -/

public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth

variable {K : Type} [Field K]

private theorem atAxis (a : Vec K 3) (j : Fin 3) :
    eval (Pi.single j 1) (linForm a) = a j := by simp [linForm,Pi.single_apply]

private theorem projectedEval {E : Type} [Field E] [Algebra K E] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (z : Vec E n) (H : Poly K m) :
    aeval (R := K) z (aeval (projectionForms (k := K) A) H) = aeval (intMap A z) H := by
  simp only [comp_aeval_apply,aeval_projectionForms]

/-- In a relation WL+Q=0 on the source, L cannot divide Q. Otherwise
the fourth coordinate is already a plane linear form on the source. -/
private theorem quadric_not_divisible (I : Ideal (Poly K 4)) (prime : IsProjectiveIdeal I)
    (space : ¬ ∃ v : Vec K 4, v ≠ 0 ∧ linForm v ∈ I) (u : ℤ × ℤ) (G : Poly K 3)
    (kerG : RingHom.ker (projectionMap I (boundaryCentreMatrix u)) = Ideal.span {G}) (degG : G.totalDegree = 3)
    {L Q : Poly K 3} (linear : L.IsHomogeneous 1) (nz : L ≠ 0) (quad : Q.IsHomogeneous 2)
    (rel : X 3 * aeval (projectionForms (boundaryCentreMatrix u)) L +
      aeval (projectionForms (boundaryCentreMatrix u)) Q ∈ I) : ¬ L ∣ Q := by
  rintro ⟨H,eq⟩
  let M := homogeneousComponent 1 H
  have prod : Q = M*L := by
    have h := congrArg (homogeneousComponent 2) (eq.trans (mul_comm L H))
    simpa only [homogeneousComponent_eq_self quad,component_mul_form linear, ite_eq_left (by decide : 1 ≤ 2)] using h
  let A := boundaryCentreMatrix u
  let sub := aeval (R := K) (projectionForms (k := K) A)
  let F := X (3:Fin 4) + sub M
  have memProd : F*sub L ∈ I := by
    change X (3:Fin 4)*sub L + sub Q ∈ I at rel
    simpa only [F,add_mul,prod,map_mul] using rel
  have mem : F ∈ I := (prime.2.1.mem_or_mem memProd).resolve_right (fun van ↦
    nz (projectedQuadric_eq_zero kerG degG (linear.totalDegree_le.trans (by decide))
      (Ideal.Quotient.eq_zero_iff_mem.mpr van)))
  have hM : M.IsHomogeneous 1 := homogeneousComponent_mem ..
  have hom : F.IsHomogeneous 1 := (isHomogeneous_X K _).add (by
    simpa only [one_mul,mul_one] using hM.aeval (projectionForms A) (projectionForms_hom A))
  obtain ⟨v,hv⟩ := homogeneous_one hom
  have centre : intMap A ![(0:K),u.1,u.2,1] = 0 := by
    rw [boundaryCentreMatrix_apply]; ext i; fin_cases i <;> simp
  have atZero : eval 0 M = 0 := by simpa using hM.eval_smul (0:K) (0 : Vec K 3)
  have test : eval ![(0:K),u.1,u.2,1] F = 1 := by
    change aeval ![(0:K),u.1,u.2,1] (X 3 + aeval (projectionForms A) M) = 1
    rw [map_add,aeval_X,projectedEval,centre,aeval_eq_eval,atZero,add_zero]; rfl
  apply space ⟨v,?_,hv ▸ mem⟩
  rintro rfl
  simp [hv,linForm] at test

private theorem twoPlaneForms_meet (a b : Vec K 3) :
    ∃ y : Vec K 3, y ≠ 0 ∧ eval y (linForm a) = 0 ∧ eval y (linForm b) = 0 := by
  let E := LinearMap.pi ![(dotProductEquiv K (Fin 3)) a,(dotProductEquiv K (Fin 3)) b]
  have null : ∃ y, E y = 0 ∧ y ≠ 0 := by
    by_contra! trivial
    have le := LinearMap.finrank_le_finrank_of_injective (f := E)
      (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr trivial))
    simp only [finrank_fin_fun] at le
    omega
  obtain ⟨y,hy,nz⟩ := null
  refine ⟨y,nz,?_,?_⟩
  · simpa [E,linForm,dotProduct] using congrFun hy 0
  · simpa [E,linForm,dotProduct] using congrFun hy 1

/-- The singularity is rational over the original field. Only its lift
to the space curve may require an algebraic extension. -/
theorem spaceCubic_plane_singular (I : Ideal (Poly K 4)) (prime : IsProjectiveIdeal I)
    (degree : DimDegree I 1 3) (space : ¬ ∃ v : Vec K 4, v ≠ 0 ∧ linForm v ∈ I)
    (points : Fin 7 ↪ ↥(idealPoints I)) (u : ℤ × ℤ) (G : Poly K 3)
    (kernel : RingHom.ker (projectionMap I (boundaryCentreMatrix u)) = Ideal.span {G})
    (degG : G.totalDegree = 3) (image : projectionGeometry I (boundaryCentreMatrix u) G) :
    ∃ y : Vec K 3, y ≠ 0 ∧ y ∈ singularCone G := by
  let A := boundaryCentreMatrix u
  let sub := aeval (R := K) (projectionForms (k := K) A)
  let ψ := projectionMap I A
  obtain ⟨a,Q,na,_,qh,ar⟩ := spaceCubic_quadric_missing I prime degree points A G kernel degG 0
  obtain ⟨j,hj⟩ : ∃ j, a j ≠ 0 := Function.ne_iff.mp na
  obtain ⟨b,R,nb,bj,rh,br⟩ := spaceCubic_quadric_missing I prime degree points A G kernel degG j
  let L := linForm a
  let M := linForm b
  obtain ⟨k,bk⟩ : ∃ k, b k ≠ 0 := Function.ne_iff.mp nb
  have nm : M ≠ 0 := fun z ↦ bk ((atAxis b k).symm.trans (by change eval _ M = 0; rw [z,map_zero]))
  have lin := planeLinHom b
  have ml : ¬ M ∣ L := by
    rintro ⟨h,eq⟩
    have h' := congrArg (eval (Pi.single j 1)) eq
    exact hj (by simpa only [L,M,map_mul,atAxis,bj,zero_mul] using h')
  have mr := quadric_not_divisible I prime space u G kernel degG lin nm rh br
  have mp : Prime M := (irreducible_of_totalDegree_eq_one (lin.totalDegree nm) (by
    intro c h; apply isUnit_iff_ne_zero.mpr; rintro rfl
    exact nm (MvPolynomial.ext M 0 fun d ↦ by simpa using h d))).prime
  let H := L*R-M*Q
  have nh : H ≠ 0 := by
    intro z
    have div : M ∣ L*R := (sub_eq_zero.mp z) ▸ dvd_mul_right M Q
    exact mr ((mp.dvd_mul.mp div).resolve_left ml)
  let w := Ideal.Quotient.mk I (X 3)
  have relA : w*ψ L+ψ Q = 0 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr ar
    simpa only [ψ,w,projectionMap,L,M,AlgHom.comp_apply,Ideal.Quotient.mkₐ_eq_mk,map_add,map_mul] using h
  have relB : w*ψ M+ψ R = 0 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr br
    simpa only [ψ,w,projectionMap,L,M,AlgHom.comp_apply,Ideal.Quotient.mkₐ_eq_mk,map_add,map_mul] using h
  have divides : G ∣ H := by
    apply Ideal.mem_span_singleton.mp
    rw [← kernel]
    change ψ (L*R-M*Q) = 0
    rw [map_sub,map_mul,map_mul]
    linear_combination ψ L * relB - ψ M * relA
  obtain ⟨T,eq⟩ := divides
  have ng : G ≠ 0 := left_ne_zero_of_mul (eq ▸ nh)
  have nt : T ≠ 0 := right_ne_zero_of_mul (eq ▸ nh)
  have upper : H.totalDegree ≤ 3 :=
    (((planeLinHom a).mul rh).sub (lin.mul qh)).totalDegree_le
  rw [eq,totalDegree_mul_of_isDomain ng nt,degG] at upper
  have scalar := totalDegree_eq_zero_iff_eq_C.mp (show T.totalDegree = 0 by omega)
  let c := T.coeff 0
  have nc : c ≠ 0 := fun z ↦ nt (scalar.trans (by rw [show T.coeff 0 = 0 from z,map_zero]))
  have scaled : H = G*C c := eq.trans (congrArg (G*·) scalar)
  obtain ⟨y,ny,ay,by'⟩ := twoPlaneForms_meet a b
  have gy : eval y G = 0 := (mul_eq_zero.mp (show eval y G*c = 0 by
    have zero : eval y H = 0 := by simp [H,L,M,ay,by']
    simpa only [scaled,map_mul,eval_C] using zero)).resolve_right nc
  let ι := algebraMap K (Alg K)
  let v := ι ∘ y
  have on : v ∈ intMap A '' zeroLocus (Alg K) I := by
    rw [image.2.1]; exact (map_eval ι y G).symm.trans ((congrArg ι gy).trans ι.map_zero)
  obtain ⟨z,hz,lift⟩ := on
  have vanish {D S : Poly K 3} (atY : eval y D = 0) (rel : X 3*sub D+sub S ∈ I) : eval y S = 0 := by
    have hz' := hz _ rel
    change aeval z (X 3*aeval (projectionForms A) D+aeval (projectionForms A) S) = 0 at hz'
    rw [map_add,map_mul,aeval_X,projectedEval,projectedEval,lift] at hz'
    have ev (f : Poly K 3) : aeval v f = ι (eval y f) := by
      change eval₂ ι (ι ∘ y) f = _
      exact (hom_eval₂ f (RingHom.id K) ι y).symm
    rw [ev,ev,atY,map_zero,mul_zero,zero_add] at hz'
    exact (map_eq_zero_iff ι ι.injective).mp hz'
  have qy := vanish ay ar
  have ry := vanish by' br
  refine ⟨y,ny,gy,fun i ↦ ?_⟩
  have h := congrArg (fun f : Poly K 3 ↦ eval y (pderiv i f)) scaled
  simpa [H,L,M,ay,by',qy,ry,nc] using h.symm

end DimensionGrowth
