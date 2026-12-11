/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointReducedPhaseDescent

/-! Exact comparison of the two `Claim.nonsplitOrthogonality` traces over a finite field which
already carries the adapted frame. The phase on the incidence is exactly
`Endpoint.reduced`, in both the one-scalar and two-scalar cases. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.Endpoint

variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)

private def splitCoordinates (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t)) :
    (Vec k (t+2) × Vec k f) ≃ Vec k (2+n) where
  toFun za := Fin.append (back za.1) (e.symm (za.2,front za.1))
  invFun y := (Fin.append (e (back y)).2 (front y),(e (back y)).1)
  left_inv := by
    rintro ⟨z,a⟩
    have tail : back (m:=2) (Fin.append (back (m:=t) z) (e.symm (a,front z))) = e.symm (a,front z) :=
      funext fun i ↦ Fin.append_right _ _ i
    have head : front (n:=n) (Fin.append (back (m:=t) z) (e.symm (a,front z))) = back z :=
      funext fun i ↦ Fin.append_left _ _ i
    dsimp only
    rw [tail,head,e.apply_symm_apply]
    exact Prod.ext Fin.append_castAdd_natAdd rfl
  right_inv y := by
    let a := e (back (m:=2) y)
    have tail : back (m:=t) (Fin.append a.2 (front (n:=n) y)) = front y := funext fun i ↦ Fin.append_right _ _ i
    have head : front (n:=2) (Fin.append a.2 (front (n:=n) y)) = a.2 := funext fun i ↦ Fin.append_left _ _ i
    change Fin.append (back (Fin.append a.2 (front y))) (e.symm (a.1,front (Fin.append a.2 (front y))))=y
    rw [tail,head,Prod.mk.eta,e.symm_apply_apply]
    exact Fin.append_castAdd_natAdd

private theorem splitCoordinates_ground (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t)) (over : endpointFrameOver E e)
    (z : Vec k (t+2)) (a : Vec k f) :
    extendVec (algebraMap k (Alg k)) (splitCoordinates e (z,a)) =
      E.scalarLift (extendVec (algebraMap k (Alg k)) a) (extendVec (algebraMap k (Alg k)) z) := by
  funext i
  cases i using Fin.addCases with
  | left j => simp [splitCoordinates,scalarLift,extendVec,back]
  | right j =>
    change (algebraMap k (Alg k)) (Fin.append (back z) (e.symm (a,front z)) (j.natAdd 2)) =
      (Fin.append _ (E.frame.symm (extendVec _ a,extendVec _ (front z)))) (j.natAdd 2)
    rw [Fin.append_right,Fin.append_right,E.frameSymm_ground e over]
    rfl

/-- Each original rational fibre contributes precisely `q^f` copies of
the reduced phase on its incidence and zero off it, also for empty masks
and dimension-zero free spaces. -/
theorem splitScalarTrace [Fintype k] (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t)) (over : endpointFrameOver E e)
    (h l : Vec k n) (pair : Bool) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    let ι := Algebra.ofId k (Alg k)
    extensionSum (E.originalScalarPhase h l pair) ι ψ 0 =
      (Fintype.card k : ℂ)^f * extensionSum (E.reduced h l pair) ι ψ 0 := by
  classical
  intro ι
  let j := algebraMap k (Alg k)
  let P := E.originalScalarPolynomial h l
  let A := E.originalScalarPhase h l pair
  let R := E.reduced h l pair
  let S := splitCoordinates e
  have inv (v : k) : geometricValue ι (j v)=v := Function.leftInverse_invFun ι.injective v
  have one : geometricValue ι 1=1 := by simpa only [map_one] using inv 1
  have orig (y : Vec k (2+n)) : A.value 0 (extendVec j y) = j (eval y P) := (MvPolynomial.map_eval ..).symm
  have unitA (y) : A.unit 0 y = 1 := rfl
  have unitR (z) : (E.reduced h l pair).unit 0 z = 1 := rfl
  have zpar : extendVec ι.toRingHom (0 : Vec k 0) = 0 := Subsingleton.elim ..
  have origSum : extensionSum A ι ψ 0 = ∑ y, if extendVec j y ∈ A.domain 0 then ψ (eval y P) else 0 := by
    unfold extensionSum
    simp only [zpar,unitA,one,map_one,Int.cast_one,one_mul]
    change (∑ y, if extendVec j y ∈ A.domain 0 then extendChar ψ (geometricValue ι (A.value 0 (extendVec j y))) else 0) = _
    simp only [orig,inv,extendChar,AddChar.coe_mk,Algebra.trace_self_apply]
  rw [origSum,←S.sum_comp,Fintype.sum_prod_type,extensionSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  let zg := extendVec j z
  let g (a : Vec k f) := eval (S (z,a)) P
  let V (i : Fin f) := g (Pi.single i 1) - g 0
  let cond := E.scalarLift 0 zg ∈ A.domain 0
  have zfree : extendVec j (0 : Vec k f) = 0 := by ext; simp [extendVec]
  have along (a : Vec k f) :
      j (g a) = dot (extendVec j a) (E.freeCoefficient h l zg) + R.value 0 zg :=
    (orig _).symm.trans ((congrArg (A.value 0) (E.splitCoordinates_ground e over z a)).trans
      (E.scalarLift_value h l pair _ _))
  have base : j (g 0) = R.value 0 zg := by simpa only [zfree,dot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add] using along 0
  have image : extendVec j V = E.freeCoefficient h l zg := by
    funext i
    have axis : extendVec j (Pi.single i (1:k)) = Pi.single i 1 := by
      funext m; simp [extendVec,Pi.single_apply,apply_ite]
    change j (g (Pi.single i 1)-g 0) = _
    rw [map_sub,along,base,axis,add_sub_cancel_right]
    exact single_one_dotProduct .. 
  have linear (a) : g a = dot V a + g 0 := j.injective (by
    rw [map_add,along,base,endpoint_extendDot,image]
    exact congrArg (· + R.value 0 zg) (dotProduct_comm ..))
  have domain (a) : extendVec j (S (z,a)) ∈ A.domain 0 ↔ cond := by
    rw [E.splitCoordinates_ground e over z a]
    exact (E.scalarLift_domain h l pair _ _).trans (E.scalarLift_domain h l pair 0 _).symm
  have zero : E.freeCoefficient h l zg = 0 ↔ V=0 := by
    rw [←image]
    exact ⟨fun hz ↦ funext fun i ↦ j.injective ((congrFun hz i).trans (map_zero j).symm),
      fun hz ↦ by rw [hz,zfree]⟩
  have incidence : zg ∈ R.domain 0 ↔ cond ∧ V=0 := (E.reduced_domain_coefficient h l pair zg).trans
    (and_congr_right fun _ ↦ zero)
  simp only [zpar,unitR,one,map_one,Int.cast_one,one_mul,extendChar,AddChar.coe_mk,Algebra.trace_self_apply]
  change (∑ a : Vec k f, if extendVec j (S (z,a)) ∈ A.domain 0 then ψ (g a) else 0) =
    (Fintype.card k : ℂ)^f * (if zg ∈ R.domain 0 then ψ (geometricValue ι (R.value 0 zg)) else 0)
  simp_rw [domain,incidence,←base,inv]
  by_cases good : cond
  · simp only [good,ite_true,true_and]
    have terms (a) : ψ (g a) = ψ (dot V a) * ψ (g 0) :=
      (congrArg ψ (linear a)).trans (ψ.map_add_eq_mul _ _)
    calc
      _ = (∑ a : Vec k f, ψ (dot V a)) * ψ (g 0) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ terms a
      _ = _ := by
        rw [sum_char_dot ψ nt]
        by_cases hv : V=0 <;> simp [hv]
  · simp [good]

end DimensionGrowth.Endpoint
