/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointQuadraticCoefficients
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.DegreeDropHeight
import Mathlib.Algebra.MvPolynomial.Funext

/-! An intrinsic sufficient condition for the four-normal endpoint.
The original ground-field block contains the geometric free plane,
its mask is saturated, and the cubic vanishes on that whole block. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t m s : ℕ}

theorem endpoint_geometricHomogeneous (E : Endpoint k n f t) : (geometric E.F).IsHomogeneous 3 := by
  let K := Alg k
  let A := (LinearMap.fst K (Vec K f) (Vec K t)).comp E.frame.toLinearMap
  let T := (LinearMap.snd K (Vec K f) (Vec K t)).comp E.frame.toLinearMap
  have form : geometric E.F = (∑ i : Fin f,linearPullback A (X i)*linearPullback T (E.H i))+linearPullback T E.G := by
    apply MvPolynomial.funext
    intro x
    rw [E.eqn]
    simp [dot,eval_linearPullback,A,T]
  rw [form]
  apply IsHomogeneous.add _ (homogeneous_linearPullback T E.cubic)
  exact IsHomogeneous.sum _ _ _ fun i _ ↦ (homogeneous_linearPullback A (isHomogeneous_X K i)).mul
    (homogeneous_linearPullback T (E.quad i))

/-- A vanishing cubic restriction removes the entire top-degree part
on every parallel affine slice. The lower coefficients are recovered
in the ground field from the actual evaluations. -/
theorem endpointCubicZeroBlock_models (E : Endpoint k n f t)
    (e : Vec k n ≃ₗ[k] (Vec k m × Vec k s))
    (R : Vec (Alg k) n ≃ₗ[Alg k] (Vec (Alg k) m × Vec (Alg k) s)) (two : (2:k) ≠ 0) :
    let ι := algebraMap k (Alg k)
    (∀ z, R (extendVec ι z) = (extendVec ι (e z).1,extendVec ι (e z).2)) →
    (∀ w, eval (R.symm (w,0)) (geometric E.F) = 0) →
    ∃ (A : Vec k s → Mat k m) (D : Vec k s → Vec k m) (G : Vec k s → k),
      ∀ x, (A x).IsSymm ∧ ∀ w, eval (R.symm (w,extendVec ι x)) (geometric E.F) =
        quad ((A x).map ι) w+dot (extendVec ι (D x)) w+ι (G x) := by
  classical
  intro ι over vanish
  let K := Alg k
  let frame := (splitEndpointCoordinates K m s).trans R.symm
  let P := linearPullback frame.toLinearMap (geometric E.F)
  have homogeneous : P.IsHomogeneous 3 := homogeneous_linearPullback _ (endpoint_geometricHomogeneous E)
  have value (w : Vec K m) (x : Vec K s) : eval w (freezeTrailing x P) = eval (R.symm (w,x)) (geometric E.F) := by
    rw [eval_freezeTrailing,show P = _ from rfl,eval_linearPullback]
    change eval (R.symm ((splitEndpointCoordinates K m s) (Fin.append w x))) _ = _
    rw [show splitEndpointCoordinates K m s (Fin.append w x) = (w,x) from
      Prod.ext (funext (Fin.append_left w x)) (funext (Fin.append_right w x))]
  have zero : freezeTrailing (0:Vec K s) P = 0 := MvPolynomial.funext fun w ↦ (value w 0).trans
    ((vanish w).trans (map_zero _).symm)
  have model (x : Vec k s) : ∃ (A : Mat k m) (D : Vec k m) (G : k), A.IsSymm ∧
      ∀ w, eval (R.symm (w,extendVec ι x)) (geometric E.F) = quad (A.map ι) w+dot (extendVec ι D) w+ι G := by
    let p := freezeTrailing (extendVec ι x) P
    obtain ⟨ub,top⟩ := cubicSlice_leading P homogeneous (extendVec ι x)
    change p.totalDegree ≤ 3 at ub
    rw [zero] at top
    change homogeneousComponent 3 p = 0 at top
    have degree : p.totalDegree ≤ 2 := by
      by_contra! high
      have exactDeg : p.totalDegree = 3 := by omega
      have nz : p ≠ 0 := fun z ↦ by simp [z] at high
      exact leadingPart_ne_zero nz (exactDeg ▸ top)
    have good : (2:K) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero ι).mpr two
    obtain ⟨M,L,g,symm,rep⟩ := endpointPolynomial_quadraticModel p degree good
    let F (w : Vec k m) := eval (e.symm (w,x)) E.F
    have rational (w : Vec k m) : ι (F w) = quad M (extendVec ι w)+dot L (extendVec ι w)+g := by
      have equal : R.symm (extendVec ι w,extendVec ι x) = extendVec ι (e.symm (w,x)) := by
        apply R.injective
        rw [R.apply_symm_apply,over,e.apply_symm_apply]
      calc
        _ = eval (extendVec ι (e.symm (w,x))) (geometric E.F) := MvPolynomial.map_eval ..
        _ = eval (extendVec ι w) p := equal ▸ (value _ _).symm
        _ = _ := rep _
    obtain ⟨A,D,r,sA,hA,hD,hr⟩ := endpointQuadratic_coefficientsDescend ι two F M L g symm rational
    exact ⟨A,D,r,sA,fun w ↦ by rw [hA,hD,hr,←rep,show eval w p = _ from value w _]⟩
  choose A D G models using model
  exact ⟨A,D,G,models⟩

/-- Full original-frequency support and amplitude with no cohomological
input, whenever a rational linear block containing the geometric free
plane is contained in the cubic and the original mask is constant
along that block. -/
theorem fourNormalSingle_containingCubicZero (f h s b : ℕ) :
    ∃ (C : ℝ) (b' : ℕ), ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k (f+4) f 4)
      (e : Vec k (f+4) ≃ₗ[k] (Vec k (f+h) × Vec k s))
      (R : Vec (Alg k) (f+4) ≃ₗ[Alg k] (Vec (Alg k) (f+h) × Vec (Alg k) s))
      (ψ : AddChar k ℂ),
      let ι := algebraMap k (Alg k)
      ψ ≠ 1 → ringChar k ≠ 2 → complexity E.openSet b → (∀ v, dimAtMost (singleEndpointIncidence E v) 2) →
      (∀ z, R (extendVec ι z) = (extendVec ι (e z).1,extendVec ι (e z).2)) →
      (∀ a, (R (E.frame.symm (a,0))).2 = 0) → (∀ w, eval (R.symm (w,0)) (geometric E.F) = 0) →
      (∀ (w : Vec (Alg k) (f+h)) (x : Vec k s), R.symm (w,extendVec ι x) ∈ E.openSet ↔
        R.symm (0,extendVec ι x) ∈ E.openSet) →
      ∃ S : Set (Vec (Alg k) (f+4)), complexity S b' ∧ codimAtLeast S (f-4) ∧
        ∀ l, ‖E.original ψ 0 l false‖ ≤ C*residueSize k^(f+1) ∧ (¬ geomGrid S l → E.original ψ 0 l false = 0) := by
  obtain ⟨C,b',bound⟩ := fourNormalSingle_containingQuadraticBlock f h s b
  refine ⟨C,b',?_⟩
  intro k _ _ E e R ψ ι nontriv odd mask dim over inside zero saturated
  let O := {x : Vec k s | R.symm (0,extendVec ι x) ∈ E.openSet}
  obtain ⟨A,D,G,model⟩ := endpointCubicZeroBlock_models E e R (Ring.two_ne_zero odd) over zero
  exact bound k E e R O A D G ψ nontriv odd mask dim over inside saturated (fun x _ ↦ model x)

end DimensionGrowth
