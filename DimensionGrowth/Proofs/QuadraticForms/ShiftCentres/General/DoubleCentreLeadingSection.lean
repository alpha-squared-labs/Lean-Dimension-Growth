/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.QuinticOriginalEffective
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.ScalarInvariantTopComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane

/-! The leading hyperplane has a nonintegral scheme-theoretic section
on the actual double projection. The two residual quadrics give an
explicit pair of nonzero zero divisors in its homogeneous ring. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n m : ℕ}

omit [CharZero k] in
/-- Even modulo the ideal of the projected cone, a numerator of an
independent original coordinate cannot become a linear multiple of
the denominator: its homogeneous linear quotient would lift upstairs. -/
theorem spanningCoordinate_nonzeroOnSection {S : Set (Vec k m)} {W : Set (Vec k n)}
    (prime : (vanishingIdeal k S).IsPrime) (spans : Submodule.span k S=⊤) (closed : closedCone W)
    (π : Vec k m →ₗ[k] Vec k n) (onto : Function.Surjective π) (inside : ∀ x∈S,π x∈W)
    (u : Vec k m →ₗ[k] k) (axis : ∃ z,π z=0 ∧ u z≠0) {L A : Poly k n}
    (lin : L.IsHomogeneous 1) (nl : L≠0) (quad : A.IsHomogeneous 2)
    (rel : ∀ x∈S,u x*eval (π x) L+eval (π x) A=0) :
    A∉vanishingIdeal k W⊔Ideal.span {L} := by
  intro membership
  obtain ⟨f,hf,g,hg,sum⟩ := Submodule.mem_sup.mp membership
  obtain ⟨h,rfl⟩ := Ideal.mem_span_singleton.mp hg
  let a := homogeneousComponent 1 h
  let R := a*L
  have eq := congrArg (homogeneousComponent 2) sum
  rw [map_add,mul_comm L h,component_mul_form lin,homogeneousComponent_eq_self quad] at eq
  have split : homogeneousComponent 2 f+R=A := by simpa only [ite_eq_left (by decide : 1≤2),Nat.reduceSub] using eq
  have fix : homogeneousComponent 2 f∈vanishingIdeal k W :=
    scalarStable_homogeneousComponent (fun b _ ↦ closed.2 b) hf 2
  have ringHom : R.IsHomogeneous 2 := (homogeneousComponent_mem 1 h).mul lin
  apply spanningCoordinate_not_divide prime spans π onto u axis lin nl ringHom _ (dvd_mul_left L a)
  intro x hx
  have value := congrArg (eval (π x)) split
  change eval (π x) (homogeneousComponent 2 f+R)=eval (π x) A at value
  rw [map_add,show eval (π x) (homogeneousComponent 2 f)=0 from fix _ (inside x hx),zero_add] at value
  rw [value]
  exact rel x hx

/-- The classes of A and B are both nonzero, and their product is zero,
in the coordinate ring of W intersected scheme-theoretically with L. -/
theorem SpanningCubicProjection.doubleCentre_nonintegralSection {F : Poly k ((n+1)+1)} {S : Set (Vec k ((n+1)+1))}
    {p : Vec k ((n+1)+1)} (P : SpanningCubicProjection F S p)
    (E : Vec k (n+1) ≃ₗ[k] Vec k (n+1)) (t : k) {L A B C₀ : Poly k n}
    (lin : L.IsHomogeneous 1) (nl : L≠0) (qa : A.IsHomogeneous 2) (qb : B.IsHomogeneous 2)
    (qsplit : linearPullback E.toLinearMap P.quadric=innerProjectionForm L A)
    (gsplit : linearPullback E.toLinearMap P.residual+(C t*X 0)*linearPullback E.toLinearMap P.quadric=innerProjectionForm B C₀)
    (closed : closedCone (zeroLocus k (vanishingIdeal k (Fin.tail '' (E ⁻¹' P.imageClosure)))))
    (van : L*C₀-B*A∈vanishingIdeal k (zeroLocus k (vanishingIdeal k (Fin.tail '' (E ⁻¹' P.imageClosure))))) :
    let W := zeroLocus k (vanishingIdeal k (Fin.tail '' (E ⁻¹' P.imageClosure)))
    let J := vanishingIdeal k W⊔Ideal.span {L}
    A∉J ∧ B∉J ∧ B*A∈J ∧ ¬J.IsPrime := by
  let W := zeroLocus k (vanishingIdeal k (Fin.tail '' (E ⁻¹' P.imageClosure)))
  let J := vanishingIdeal k W⊔Ideal.span {L}
  let Z := (doubleCentreFrame E t) ⁻¹' (P.frame ⁻¹' S)
  obtain ⟨prime,spans,sing,inside⟩ := P.doubleCentre_source E t qsplit gsplit
  let π : Vec k ((n+1)+1) →ₗ[k] Vec k n := LinearMap.pi fun i ↦ LinearMap.proj i.succ.succ
  let u : Vec k ((n+1)+1) →ₗ[k] k := LinearMap.proj 0
  let v : Vec k ((n+1)+1) →ₗ[k] k := LinearMap.proj (0 : Fin (n+1)).succ
  have onto : Function.Surjective π := fun y ↦ ⟨Fin.cons 0 (Fin.cons 0 y),by ext i; simp [π]⟩
  have rows (x) (hx : x∈Z) :
      v x*eval (π x) L+eval (π x) A=0 ∧ u x*eval (π x) L+eval (π x) B=0 := by
    have point : Fin.cons (u x) (Fin.cons (v x) (π x))=x := by
      change Fin.cons (x 0) (Fin.cons (Fin.tail x 0) (Fin.tail (Fin.tail x)))=x
      simp only [Fin.cons_self_tail]
    obtain ⟨q,_,gr⟩ := (innerProjectionForm_singular _ _ (u x) (Fin.cons (v x) (π x))).mp (point.symm ▸ sing hx)
    have head := gr 0
    simp only [innerProjectionForm_gradient,Fin.cons_zero] at head
    exact ⟨(innerProjectionForm_eval ..).symm.trans q,head⟩
  have a := spanningCoordinate_nonzeroOnSection prime spans closed π onto inside v
    ⟨Fin.cons 0 (Fin.cons 1 (0 : Vec k n)),by ext i; simp [π],by simp [v]⟩ lin nl qa (fun x hx ↦ (rows x hx).1)
  have b := spanningCoordinate_nonzeroOnSection prime spans closed π onto inside u
    ⟨Pi.single 0 1,by ext i; simp [π,Fin.succ_ne_zero],by simp [u]⟩ lin nl qb (fun x hx ↦ (rows x hx).2)
  have d : L*C₀-B*A∈J := (show vanishingIdeal k W≤J from le_sup_left) van
  have lead : L∈J := (show Ideal.span {L}≤J from le_sup_right) (Ideal.mem_span_singleton_self _)
  have product : B*A∈J := by simpa only [sub_sub_cancel] using J.sub_mem (J.mul_mem_right C₀ lead) d
  exact ⟨a,b,product,fun pr ↦ (pr.mem_or_mem product).elim b a⟩

end DimensionGrowth
