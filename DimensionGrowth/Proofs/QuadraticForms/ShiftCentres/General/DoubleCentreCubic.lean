/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.QuinticScrollDiscriminant
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPolarEvaluation
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-! The original cubic in independently chosen singular-centre coordinates.
Spanning excludes a linear inverse coordinate on either projection axis, so
the discriminant stays nonzero on its leading hyperplane. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n m : ℕ}

/-- Change the frame on the first image and lift its first coordinate axis
to a second point with prescribed original head coordinate. -/
def doubleCentreFrame (E : Vec k (n+1) ≃ₗ[k] Vec k (n+1)) (t : k) :
    Vec k ((n+1)+1) ≃ₗ[k] Vec k ((n+1)+1) where
  toFun z := Fin.cons (z 0+t*Fin.tail z 0) (E (Fin.tail z))
  invFun w := Fin.cons (w 0-t*(E.symm (Fin.tail w)) 0) (E.symm (Fin.tail w))
  left_inv z := by simp [Fin.cons_self_tail]
  right_inv w := by simp [Fin.cons_self_tail]
  map_add' x y := by
    funext i
    cases i using Fin.cases with
    | zero => simp [Fin.tail,mul_add]; ring
    | succ i =>
      simp only [Fin.cons_succ,Pi.add_apply]
      exact congrFun (E.map_add (Fin.tail x) (Fin.tail y)) i
  map_smul' s x := by
    funext i
    cases i using Fin.cases with
    | zero => simp [Fin.tail,smul_eq_mul]; ring
    | succ i =>
      simp only [Fin.cons_succ,Pi.smul_apply]
      exact congrFun (E.map_smul s (Fin.tail x)) i

theorem doubleCentreFrame_tail (E : Vec k (n+1) ≃ₗ[k] Vec k (n+1)) (t : k) (x : Vec k ((n+1)+1)) :
    Fin.tail (doubleCentreFrame E t x)=E (Fin.tail x) := Fin.tail_cons ..

theorem doubleCentreFrame_equation [Infinite k] (E : Vec k (n+1) ≃ₗ[k] Vec k (n+1)) (t : k)
    (Q G : Poly k (n+1)) (L A B C₀ : Poly k n)
    (q : linearPullback E.toLinearMap Q=innerProjectionForm L A)
    (g : linearPullback E.toLinearMap G+(C t*X 0)*linearPullback E.toLinearMap Q=innerProjectionForm B C₀) :
    linearPullback (doubleCentreFrame E t).toLinearMap (innerProjectionForm Q G)=
      innerProjectionForm (innerProjectionForm L A) (innerProjectionForm B C₀) := by
  apply MvPolynomial.funext
  intro z
  let w := Fin.tail z
  have qval := congrArg (eval w) q
  have gval := congrArg (eval w) g
  simp only [eval_linearPullback,LinearEquiv.coe_toLinearMap,map_add,map_mul,eval_C,eval_X] at qval gval
  rw [eval_linearPullback]
  change eval (Fin.cons (z 0+t*w 0) (E w)) (innerProjectionForm Q G)=_
  rw [innerProjectionForm_eval]
  have rhs := innerProjectionForm_eval (innerProjectionForm L A) (innerProjectionForm B C₀) (z 0) (Fin.tail z)
  rw [Fin.cons_self_tail] at rhs
  apply Eq.trans _ rhs.symm
  change (z 0+t*w 0)*eval (E w) Q+eval (E w) G=z 0*eval w (innerProjectionForm L A)+eval w (innerProjectionForm B C₀)
  linear_combination z 0*qval+gval

private theorem linearVanish_spanning {S : Set (Vec k n)} (spans : Submodule.span k S=⊤)
    {ℓ : Poly k n} (hom : ℓ.IsHomogeneous 1) (van : ℓ∈vanishingIdeal k S) : ℓ=0 := by
  obtain ⟨a,rfl⟩ := homogeneous_one hom
  have zero : a=0 := spanning_dot_eq_zero spans fun x hx ↦ by
    have val : eval x (linForm a)=0 := van _ hx
    simpa [linForm,dotProduct,mul_comm] using val
  simp [zero,linForm]

/-- If an actual coordinate recovers as a quadratic over a linear form
on a spanning prime set, the denominator cannot divide the numerator. -/
theorem spanningCoordinate_not_divide [Infinite k] {S : Set (Vec k m)} (prime : (vanishingIdeal k S).IsPrime)
    (spans : Submodule.span k S=⊤) (π : Vec k m →ₗ[k] Vec k n) (onto : Function.Surjective π)
    (u : Vec k m →ₗ[k] k) (axis : ∃ z,π z=0 ∧ u z≠0) {L A : Poly k n}
    (lin : L.IsHomogeneous 1) (nl : L≠0) (quad : A.IsHomogeneous 2)
    (rel : ∀ x∈S,u x*eval (π x) L+eval (π x) A=0) : ¬L∣A := by
  rintro ⟨f,eq⟩
  let a := homogeneousComponent 1 f
  have factor : A=a*L := by
    have part := congrArg (homogeneousComponent 2) (eq.trans (mul_comm ..))
    simpa only [homogeneousComponent_eq_self quad,component_mul_form lin,Nat.reduceSub,
      ite_eq_left (by decide : 1≤2)] using part
  let h := functionalPolynomial u+linearPullback π a
  have product : h*linearPullback π L∈vanishingIdeal k S := by
    intro x hx
    change eval x (h*linearPullback π L)=0
    simp only [h,map_mul,map_add,eval_functionalPolynomial,eval_linearPullback]
    have val := rel x hx
    rw [factor,map_mul] at val
    linear_combination val
  rcases prime.mem_or_mem product with zero|zero
  · have eqh := linearVanish_spanning spans ((functionalPolynomial_hom u).add
      (homogeneous_linearPullback π (homogeneousComponent_mem 1 f))) zero
    obtain ⟨z,z0,uz⟩ := axis
    have val := congrArg (eval z) eqh
    have offset : eval (0 : Vec k n) a=0 := by
      rw [eval_zero]; exact (homogeneousComponent_mem 1 f).coeff_eq_zero (by simp)
    change eval z (functionalPolynomial u+linearPullback π a)=eval z 0 at val
    rw [map_add,eval_functionalPolynomial,eval_linearPullback,z0,offset,add_zero,map_zero] at val
    exact uz val
  · have eqL := linearVanish_spanning spans (homogeneous_linearPullback π lin) zero
    apply nl (MvPolynomial.funext fun y ↦ ?_)
    obtain ⟨x,rfl⟩ := onto y
    simpa only [eval_linearPullback,map_zero] using congrArg (eval x) eqL

/-- The leading hyperplane cannot be a component of the resultant of
the cubic's two equations when its singular component spans. -/
theorem doubleCentreCubic_discriminant_not_dvd [Infinite k] {L A B C₀ : Poly k n}
    {S : Set (Vec k ((n+1)+1))} (prime : (vanishingIdeal k S).IsPrime) (spans : Submodule.span k S=⊤)
    (sing : S⊆singularCone (innerProjectionForm (innerProjectionForm L A) (innerProjectionForm B C₀)))
    (lin : L.IsHomogeneous 1) (nl : L≠0) (qa : A.IsHomogeneous 2) (qb : B.IsHomogeneous 2) :
    ¬L∣L*C₀-B*A := by
  let π : Vec k ((n+1)+1) →ₗ[k] Vec k n := LinearMap.pi fun i ↦ LinearMap.proj i.succ.succ
  have onto : Function.Surjective π := fun y ↦ ⟨Fin.cons 0 (Fin.cons 0 y),by ext i; simp [π]⟩
  let u : Vec k ((n+1)+1) →ₗ[k] k := LinearMap.proj 0
  let v : Vec k ((n+1)+1) →ₗ[k] k := LinearMap.proj (0 : Fin (n+1)).succ
  have point (x) (hx : x∈S) : v x*eval (π x) L+eval (π x) A=0 ∧ u x*eval (π x) L+eval (π x) B=0 := by
    let w := Fin.tail x
    obtain ⟨q,_,row⟩ := (innerProjectionForm_singular _ _ (x 0) w).mp
      (by simpa [w,Fin.cons_self_tail] using sing hx)
    have evalq := innerProjectionForm_eval L A (w 0) (Fin.tail w)
    rw [Fin.cons_self_tail] at evalq
    have grad (f g : Poly k n) : gradientAt (innerProjectionForm f g) w 0=eval (Fin.tail w) f := by
      have h := congrFun (innerProjectionForm_gradient f g (w 0) (Fin.tail w)) 0
      simpa [Fin.cons_self_tail] using h
    have atZero := row 0
    rw [grad,grad] at atZero
    exact ⟨evalq.symm.trans q,atZero⟩
  have denA := spanningCoordinate_not_divide prime spans π onto v
    ⟨Fin.cons 0 (Fin.cons 1 (0 : Vec k n)),by ext i; simp [π],by simp [v]⟩
    lin nl qa (fun x hx ↦ (point x hx).1)
  have denB := spanningCoordinate_not_divide prime spans π onto u
    ⟨Pi.single 0 1,by ext i; simp [π,Fin.succ_ne_zero],by simp [u]⟩
    lin nl qb (fun x hx ↦ (point x hx).2)
  have il := irreducible_of_totalDegree_eq_one (lin.totalDegree nl) (by
    intro c h; apply isUnit_iff_ne_zero.mpr; rintro rfl
    exact nl (MvPolynomial.ext L 0 fun d ↦ by simpa using h d))
  intro div
  have product : L∣B*A := (dvd_sub_right (dvd_mul_right L C₀)).mp div
  exact denA ((il.prime.dvd_mul.mp product).resolve_left denB)

end DimensionGrowth
