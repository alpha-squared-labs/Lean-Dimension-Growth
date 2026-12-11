/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityPolynomialPhaseExtensionTrace
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointSplitScalarTrace
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointSplitScalarTrace

/-! Over any extension carrying an adapted frame both traces can be
computed using the original endpoint and the chosen embedding into the
fixed algebraic closure of the original finite field. -/

public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.Endpoint
variable {k L : Type} [Field k] [Field L] [Algebra k L] {n f t : ℕ} (E : Endpoint k n f t)
    (ι : L →ₐ[k] Alg k) (e : Vec L n ≃ₗ[L] (Vec L f × Vec L t))
    (compat : ∀ x, E.frame (extendVec ι.toRingHom x) =
      (extendVec ι.toRingHom (e x).1,extendVec ι.toRingHom (e x).2))

include compat in
private theorem scalarLift_over_extension (z : Vec L (t+2)) (a : Vec L f) :
    extendVec ι.toRingHom (splitCoordinates e (z,a)) =
      E.scalarLift (extendVec ι.toRingHom a) (extendVec ι.toRingHom z) := by
  have backFrame : extendVec ι.toRingHom (e.symm (a,front z)) =
      E.frame.symm (extendVec ι.toRingHom a,extendVec ι.toRingHom (front z)) := by
    apply E.frame.injective
    rw [compat,e.apply_symm_apply,E.frame.apply_symm_apply]
  funext i
  cases i using Fin.addCases with
  | left j => simp [splitCoordinates,scalarLift,extendVec,back]
  | right j =>
    change ι (Fin.append (back z) (e.symm (a,front z)) (j.natAdd 2)) =
      (Fin.append _ (E.frame.symm (extendVec _ a,extendVec _ (front z)))) (j.natAdd 2)
    rw [Fin.append_right,Fin.append_right,←backFrame]
    rfl

include compat in
/-- On every extension where the frame splits, the actual original extension
sum is the size of its affine free fibre times the independent reduced extension sum.
Neither phase is rebuilt after changing the finite field. -/
theorem splitScalarTrace_over_extension [Fintype k] [Fintype L] [FiniteDimensional k L]
    (h l : Vec k n) (pair : Bool) (ψ : AddChar k ℂ) (nt : ψ≠1) :
    extensionSum (E.originalScalarPhase h l pair) ι ψ 0 =
      (Fintype.card L : ℂ)^f * extensionSum (E.reduced h l pair) ι ψ 0 := by
  classical
  let j := ι.toRingHom
  let P := MvPolynomial.map (algebraMap k L) (E.originalScalarPolynomial h l)
  let A := E.originalScalarPhase h l pair
  let R := E.reduced h l pair
  let S := splitCoordinates e
  let χ := extendChar (E:=L) ψ
  have nχ : χ≠1 := by
    obtain ⟨x,hx⟩ := AddChar.ne_one_iff.mp nt
    obtain ⟨y,hy⟩ := Algebra.trace_surjective k L x
    exact AddChar.ne_one_iff.mpr ⟨y,by simpa [χ,extendChar,hy] using hx⟩
  have inv (v : L) : geometricValue ι (j v)=v := Function.leftInverse_invFun ι.injective v
  have one : geometricValue ι 1=1 := by simpa only [map_one] using inv 1
  have coeff : MvPolynomial.map j P = geometric (E.originalScalarPolynomial h l) := by
    rw [MvPolynomial.map_map]
    exact congrArg (fun g : k →+* Alg k ↦ MvPolynomial.map g _) (RingHom.ext ι.commutes)
  have orig (y : Vec L (2+n)) : A.value 0 (extendVec j y) = j (eval y P) := by
    change eval (extendVec j y) (geometric _) = _
    rw [←coeff]
    exact (MvPolynomial.map_eval ..).symm
  have unitR (z) : (E.reduced h l pair).unit 0 z = 1 := rfl
  have zpar : extendVec ι.toRingHom (0 : Vec L 0)=0 := Subsingleton.elim _ _
  have origSum : extensionSum A ι ψ 0 = ∑ y, if extendVec j y ∈ A.domain 0 then χ (eval y P) else 0 :=
    EndpointOrthogonality.polynomialPhase_extensionSum ι (E.originalScalarDomain h pair) _ ψ
  rw [origSum,←S.sum_comp,Fintype.sum_prod_type,extensionSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  let zg := extendVec j z
  let g (a : Vec L f) := eval (S (z,a)) P
  let V (i : Fin f) := g (Pi.single i 1) - g 0
  let cond := E.scalarLift 0 zg ∈ A.domain 0
  have zfree : extendVec j (0 : Vec L f) = 0 := by ext; simp [extendVec]
  have along (a : Vec L f) :
      j (g a) = dot (extendVec j a) (E.freeCoefficient h l zg) + R.value 0 zg :=
    (orig _).symm.trans ((congrArg (A.value 0) (E.scalarLift_over_extension ι e compat z a)).trans
      (E.scalarLift_value h l pair _ _))
  have base : j (g 0) = R.value 0 zg := by simpa only [zfree,dot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add] using along 0
  have image : extendVec j V = E.freeCoefficient h l zg := by
    funext i
    have axis : extendVec j (Pi.single i (1:L)) = Pi.single i 1 := by
      funext m; simp [extendVec,Pi.single_apply,apply_ite]
    change j (g (Pi.single i 1)-g 0) = _
    rw [map_sub,along,base,axis,add_sub_cancel_right]
    exact single_one_dotProduct .. 
  have linear (a) : g a = dot V a + g 0 := j.injective (by
    have dj : j (dot V a) = dot (extendVec j V) (extendVec j a) := by simp [dot,extendVec]
    rw [map_add,along,base,dj,image]
    exact congrArg (· + R.value 0 zg) (dotProduct_comm ..))
  have domain (a) : extendVec j (S (z,a)) ∈ A.domain 0 ↔ cond := by
    rw [E.scalarLift_over_extension ι e compat z a]
    exact (E.scalarLift_domain h l pair _ _).trans (E.scalarLift_domain h l pair 0 _).symm
  have zero : E.freeCoefficient h l zg = 0 ↔ V=0 := by
    rw [←image]
    exact ⟨fun hz ↦ funext fun i ↦ j.injective ((congrFun hz i).trans (map_zero j).symm),
      fun hz ↦ by rw [hz,zfree]⟩
  have incidence : zg ∈ R.domain 0 ↔ cond ∧ V=0 := (E.reduced_domain_coefficient h l pair zg).trans
    (and_congr_right fun _ ↦ zero)
  simp only [zpar,unitR,one,map_one,Int.cast_one,one_mul]
  change (∑ a : Vec L f, if extendVec j (S (z,a)) ∈ A.domain 0 then χ (g a) else 0) =
    (Fintype.card L : ℂ)^f * (if zg ∈ R.domain 0 then χ (geometricValue ι (R.value 0 zg)) else 0)
  simp_rw [domain,incidence,←base,inv]
  by_cases good : cond
  · simp only [good,ite_true,true_and]
    have terms (a) : χ (g a) = χ (dot V a) * χ (g 0) :=
      (congrArg χ (linear a)).trans (χ.map_add_eq_mul _ _)
    calc
      _ = (∑ a : Vec L f, χ (dot V a)) * χ (g 0) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ terms a
      _ = _ := by
        rw [sum_char_dot χ nχ]
        by_cases hv : V=0 <;> simp [hv]
  · simp [good]

end DimensionGrowth.Endpoint
