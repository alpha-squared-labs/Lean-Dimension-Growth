/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.DoubleCentreCubic
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Algebra.MvPolynomial.Funext

/-! A translation preserving the quartic discriminant and the leading
linear form lifts to a vertex of the original double-centre cubic. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}

omit [IsAlgClosed k] [CharZero k] in
private theorem polar_product (f g : Poly k n) (w : Vec k n) :
    polar (f*g) w=polar f w*g+f*polar g w := by
  simp only [polar,Derivation.leibniz,smul_eq_C_mul,smul_eq_mul,Finset.mul_sum,Finset.sum_mul,
    ←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- On the hyperplane L=0 the two factors of the nonzero restriction
of the discriminant are constant along every direction preserving L and
the discriminant. Their directional derivatives are thus divisible by L. -/
theorem innerPencil_vertexDivisibility {L A B C₀ : Poly k n} (lin : L.IsHomogeneous 1) (nl : L≠0)
    (nonfactor : ¬L∣L*C₀-B*A) (w : Vec k n) (wL : polar L w=0) (wD : polar (L*C₀-B*A) w=0) :
    L∣polar A w ∧ L∣polar B w := by
  let D := L*C₀-B*A
  let I : Ideal (Poly k n) := Ideal.span {L}
  let U := {x∈zeroLocus k I | eval x D≠0}
  have il := irreducible_of_totalDegree_eq_one (lin.totalDegree nl) (by
    intro c h; apply isUnit_iff_ne_zero.mpr; rintro rfl
    exact nl (MvPolynomial.ext L 0 fun d ↦ by simpa using h d))
  have prime : I.IsPrime := (Ideal.span_singleton_prime nl).mpr il.prime
  have dense : vanishingIdeal k U≤I := vanishingIdeal_le_prime_of_open I prime D
    (fun h ↦ nonfactor (Ideal.mem_span_singleton.mp h)) U (fun _ hx hd ↦ ⟨hx,hd⟩)
  have van (x : Vec k n) (hx : x∈U) : eval x (polar A w)=0 ∧ eval x (polar B w)=0 := by
    let φ := aeval (R:=k) (fun i ↦ Polynomial.C (x i)+Polynomial.C (w i)*Polynomial.X)
    have atZero (f : Poly k n) : (φ f).eval 0=eval x f := by
      simpa only [zero_smul,add_zero] using eval_aeval_C_add_C_mul_X f x w 0
    have deriv (f : Poly k n) : (φ f).derivative=φ (polar f w) := derivative_aeval_C_add_C_mul_X f x w
    have constant (f : Poly k n) (zero : polar f w=0) : φ f=Polynomial.C (eval x f) := by
      have h := Polynomial.eq_C_of_derivative_eq_zero (show (φ f).derivative=0 by rw [deriv,zero,map_zero])
      simpa only [Polynomial.coeff_zero_eq_eval_zero,atZero] using h
    have zL := hx.1 L (Ideal.mem_span_singleton_self L)
    have level : φ L=0 := (constant L wL).trans (by rw [show eval x L=0 from zL,map_zero])
    have factors : φ B*φ A= -Polynomial.C (eval x D) := by
      have equality := constant D wD
      change φ (L*C₀-B*A)=_ at equality
      rw [map_sub,map_mul,map_mul,level,zero_mul,zero_sub] at equality
      exact neg_eq_iff_eq_neg.mp equality
    have nf : φ B*φ A≠0 := factors.trans_ne (neg_ne_zero.mpr (Polynomial.C_ne_zero.mpr hx.2))
    have degree := Polynomial.natDegree_mul (left_ne_zero_of_mul nf) (right_ne_zero_of_mul nf)
    rw [factors,Polynomial.natDegree_neg,Polynomial.natDegree_C] at degree
    have vanish (f : Poly k n) (deg : (φ f).natDegree=0) : eval x (polar f w)=0 := by
      have dvd := Polynomial.derivative_eq_zero.mpr deg
      rw [deriv] at dvd
      rw [←atZero,dvd,Polynomial.eval_zero]
    exact ⟨vanish A (by omega),vanish B (by omega)⟩
  exact ⟨Ideal.mem_span_singleton.mp (dense (fun x hx ↦ (van x hx).1)),
    Ideal.mem_span_singleton.mp (dense (fun x hx ↦ (van x hx).2))⟩

omit [IsAlgClosed k] [CharZero k] in
private theorem eval_polar_head (Q G : Poly k n) (p u : k) (w y : Vec k n) :
    eval (Fin.cons u y) (polar (innerProjectionForm Q G) (Fin.cons p w))=
      p*eval y Q+u*eval y (polar Q w)+eval y (polar G w) := by
  simp only [eval_polar_eq_dot_gradient,innerProjectionForm_gradient,dot,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  have inner (i : Fin n) : w i*(u*gradientAt Q y i)=u*(w i*gradientAt Q y i) := by ring
  simp only [inner,add_assoc]

/-- A vertex direction w of the discriminant in ker L lifts by two
scalar corrections to a vertex of the cubic in its original pair of axes. -/
theorem innerPencil_cubicVertexLift {L A B C₀ : Poly k n} (lin : L.IsHomogeneous 1) (nl : L≠0)
    (qa : A.IsHomogeneous 2) (qb : B.IsHomogeneous 2) (nonfactor : ¬L∣L*C₀-B*A)
    (w : Vec k n) (wL : polar L w=0) (wD : polar (L*C₀-B*A) w=0) :
    ∃ (p q : k), Fin.cons p (Fin.cons q w)∈vertex (innerProjectionForm (innerProjectionForm L A) (innerProjectionForm B C₀)) := by
  obtain ⟨da,db⟩ := innerPencil_vertexDivisibility lin nl nonfactor w wL wD
  have scalar (Q : Poly k n) (hom : Q.IsHomogeneous 2) (div : L∣polar Q w) : ∃ a : k,polar Q w=C a*L := by
    obtain ⟨f,eq⟩ := div
    have one : (polar Q w).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ by
      rw [smul_eq_C_mul]
      exact (show (pderiv i Q).IsHomogeneous 1 from hom.pderiv).C_mul _
    have h := congrArg (homogeneousComponent 1) (eq.trans (mul_comm ..))
    refine ⟨f.coeff 0,?_⟩
    simpa only [homogeneousComponent_eq_self one,component_mul_form lin,ite_eq_left le_rfl,Nat.sub_self,
      homogeneousComponent_zero,constantCoeff_eq] using h
  obtain ⟨a,wa⟩ := scalar A qa da
  obtain ⟨b,wb⟩ := scalar B qb db
  have deriv : polar (L*C₀-B*A) w=polar (L*C₀) w-polar (B*A) w := by
    simp [polar,smul_sub,Finset.sum_sub_distrib]
  rw [deriv,polar_product,polar_product,wL,wa,wb,zero_mul,zero_add] at wD
  have wc : polar C₀ w=C a*B+C b*A := by
    apply mul_left_cancel₀ nl
    linear_combination wD
  refine ⟨-b,-a,?_⟩
  change polar _ _=0
  apply MvPolynomial.funext
  intro z
  let y := Fin.tail (Fin.tail z)
  have rep : Fin.cons (z 0) (Fin.cons (Fin.tail z 0) y)=z := by simp [y,Fin.cons_self_tail]
  rw [←rep,eval_polar_head,innerProjectionForm_eval,eval_polar_head,eval_polar_head,wL,wa,wb,wc]
  simp only [map_mul,map_add,eval_C,map_zero]
  ring

end DimensionGrowth
