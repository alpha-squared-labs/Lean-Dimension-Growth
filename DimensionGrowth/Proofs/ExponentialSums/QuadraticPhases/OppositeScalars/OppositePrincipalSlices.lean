/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicPhase
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositePhysicalKernel
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SymmetricPrincipalMinor
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointQuadraticBlock

/-! On a principal coordinate block of the cubic Hessian, each frozen
opposite-scalar phase is a nonsingular quadratic in the original variables.
The scalar denominator in the resulting transform is N(Q)^(-2). -/

public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {n r s : ℕ}

/-- The original complementary coordinates are fixed individually. The
permutation merely enumerates the selected principal rows and columns. -/
theorem oppositeDifference_principalSlice [NeZero (2:k)] [NeZero (3:k)] (F : Poly k n)
    (hom : F.IsHomogeneous 3) (h : Vec k n) (e : Fin (r+s) ≃ Fin n) (z : Vec k s) :
    let p := fun i : Fin r ↦ e (i.castAdd s)
    let A := (hessian F h).submatrix p p
    ∃ (l : Vec k r) (c : k), ∀ x : Vec k r,
      let y := (Fin.append x z) ∘ e.symm
      eval (y+h) F-eval y F=(2:k)⁻¹*quad A x+dot l x+c := by
  intro p A
  let H := hessian F h
  let J (x : Vec k r) : Vec k n := (Fin.append x 0) ∘ e.symm
  let w := (2:k)⁻¹ • h
  let u := (Fin.append (0:Vec k r) z) ∘ e.symm+w
  have double : w+w=h := by
    rw [show w+w=((2:k)⁻¹+(2:k)⁻¹) • h from (add_smul ..).symm]
    field_simp [NeZero.ne (2:k)];simp
  have pick (x : Vec k r) (v : Vec k n) : (J x) ⬝ᵥ v=x ⬝ᵥ (v ∘ p) := by
    rw [dotProduct,←e.sum_comp (fun i ↦ (J x) i*v i),Fin.sum_univ_add]
    simp only [J,Function.comp_apply,Equiv.symm_apply_apply,Fin.append_left,Fin.append_right,Pi.zero_apply,
      zero_mul,Finset.sum_const_zero,add_zero]
    rfl
  have column (x : Vec k r) (i : Fin n) : (H *ᵥ J x) i=(fun j ↦ H i (p j)) ⬝ᵥ x :=
    (dotProduct_comm (H i) (J x)).trans ((pick x (H i)).trans (dotProduct_comm ..))
  have qJ (x : Vec k r) : quad H (J x)=quad A x := by
    change (J x) ⬝ᵥ (H *ᵥ J x)=x ⬝ᵥ (A *ᵥ x)
    rw [pick]
    exact congrArg (x ⬝ᵥ ·) (funext fun i ↦ column x (p i))
  let l := (H *ᵥ u) ∘ p
  have cross (x : Vec k r) : quad H (J x+u)=quad A x+2*dot l x+quad H u := by
    change (J x+u) ⬝ᵥ (H *ᵥ (J x+u))=_
    rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,(hessian_isSymm F h).dotProduct_mulVec_comm (x:=u) (y:=J x)]
    change quad H (J x)+(J x) ⬝ᵥ (H *ᵥ u)+((J x) ⬝ᵥ (H *ᵥ u)+quad H u)=_
    rw [qJ,pick,dotProduct_comm x]
    change _=quad A x+2*(((H *ᵥ u) ∘ p) ⬝ᵥ x)+quad H u
    ring
  refine ⟨l,(2:k)⁻¹*quad H u+eval h F/4,?_⟩
  intro x y
  have rebuild : y+w=J x+u := by
    apply funext
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j using Fin.addCases <;>
      simp [y,J,u,-Fin.natAdd_eq_addNat]
  have phase := oppositeCubic_midpoint hom h (y+w)
  change eval (y+w+w) F-eval (y+w-w) F=(2:k)⁻¹*quad H (y+w)+eval h F/4 at phase
  rw [add_assoc,double,add_sub_cancel_right,rebuild,cross] at phase
  rw [phase]
  field_simp [NeZero.ne (2:k)]
  ring

variable [Fintype k]

/-- Exact physical orthogonality before completion in a principal block. -/
theorem oppositePhysicalKernel_character (ψ : AddChar k ℂ) (nontriv : ψ≠1) (F : Poly k n)
    (h y : Vec k n) : (oppositePhysicalKernel F h y:ℂ)=(Fintype.card k:ℂ)⁻¹^2*
      ∑ a : k, if a=0 then 0 else ψ (a*(eval (y+h) F-eval y F)) := by
  let q := (Fintype.card k:ℂ)
  let d := eval (y+h) F-eval y F
  have full : (∑ a : k,ψ (a*d))=(if d=0 then q else 0) := by
    simpa only [q,Nat.cast_ite,Nat.cast_zero] using AddChar.sum_mulShift d (AddChar.IsPrimitive.of_ne_one nontriv)
  have one : (∑ a : k,if a=0 then ψ (a*d) else 0)=1 := by simp
  have scalars : (∑ a : k,if a=0 then 0 else ψ (a*d))=(if d=0 then q else 0)-1 := by
    apply eq_sub_of_add_eq
    rw [←one,←Finset.sum_add_distrib,←full]
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases z : a=0 <;> simp [z]
  change _=q⁻¹^2*∑ a : k, if a=0 then 0 else ψ (a*d)
  rw [scalars]
  have nq : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases eq : eval (y+h) F=eval y F
  · simp only [oppositePhysicalKernel,eq,d,sub_self,ite_true,Complex.ofReal_sub,Complex.ofReal_pow,
      Complex.ofReal_inv,Complex.ofReal_natCast]
    change q⁻¹-q⁻¹^2=q⁻¹^2*(q-1)
    field_simp
  · simp [oppositePhysicalKernel,d,sub_eq_zero,eq,q]

/-- A rank-sized nonsingular principal block yields N(Q)^(r/2)/N(Q)
after summing the scalar, for every original complementary tuple and twist. -/
theorem oppositePrincipalSlice_FT [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nontriv : ψ≠1)
    (odd : ringChar k≠2) (F : Poly k n) (hom : F.IsHomogeneous 3) (h : Vec k n)
    (e : Fin (r+s) ≃ Fin n) (z : Vec k s) (v : Vec k r) :
    let p := fun i : Fin r ↦ e (i.castAdd s)
    IsUnit ((hessian F h).submatrix p p) →
    ‖singleFT ψ (fun x ↦ (oppositePhysicalKernel F h ((Fin.append x z) ∘ e.symm):ℂ)) v‖≤
      residueSize k^((r:ℝ)/2)/residueSize k := by
  intro p regular
  let A := (hessian F h).submatrix p p
  let y (x : Vec k r) : Vec k n := (Fin.append x z) ∘ e.symm
  let d (x : Vec k r) := eval (y x+h) F-eval (y x) F
  obtain ⟨l,c,frozen⟩ := oppositeDifference_principalSlice F hom h e z
  have phase (a : k) (na : a≠0) :
      ‖∑ x : Vec k r,ψ (a*d x+dot v x)‖=residueSize k^((r:ℝ)/2) := by
    let f := a • l+v
    have value (x : Vec k r) : a*d x+dot v x=((a*(2:k)⁻¹)*quad A x+dot f x)+a*c := by
      change a*(eval (y x+h) F-eval (y x) F)+dot v x=_
      rw [frozen]
      change _=(a*(2:k)⁻¹)*quad A x+(a • l+v) ⬝ᵥ x+a*c
      rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
      change a*((2:k)⁻¹*quad A x+l ⬝ᵥ x+c)+v ⬝ᵥ x=_
      ring
    simp only [value,AddChar.map_add_eq_mul,←Finset.sum_mul,norm_mul,AddChar.norm_apply,mul_one]
    simpa only [phaseSum,Set.mem_univ,ite_true,AddChar.map_add_eq_mul] using nonsingularScaledQuadratic_norm ψ nontriv odd
      A ((hessian_isSymm F h).submatrix p) regular (a*(2:k)⁻¹) (mul_ne_zero na (inv_ne_zero (NeZero.ne (2:k)))) f
  let q := residueSize k
  let X := q^((r:ℝ)/2)
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have xp : 0≤X := Real.rpow_nonneg qp.le _
  let summand (a : k) (x : Vec k r) := if a=0 then 0 else ψ (a*d x+dot v x)
  have per (x : Vec k r) : (oppositePhysicalKernel F h (y x):ℂ)*ψ (dot v x)=
      (Fintype.card k:ℂ)⁻¹^2*∑ a : k,summand a x := by
    rw [oppositePhysicalKernel_character ψ nontriv,mul_assoc,Finset.sum_mul]
    apply congrArg _
    apply Finset.sum_congr rfl
    intro a _
    by_cases zero : a=0 <;> simp [summand,d,zero,AddChar.map_add_eq_mul]
  have eq : singleFT ψ (fun x ↦ (oppositePhysicalKernel F h (y x):ℂ)) v=
      (Fintype.card k:ℂ)⁻¹^2*∑ a : k,∑ x : Vec k r,summand a x := by
    simp only [singleFT,per,←Finset.mul_sum];rw [Finset.sum_comm]
  have bound : ‖∑ a : k,∑ x : Vec k r,summand a x‖≤q*X := calc
    _ ≤ ∑ _a : k,X := (norm_sum_le ..).trans <| Finset.sum_le_sum (fun a _ ↦ by
      by_cases zero : a=0
      · simpa [summand,zero] using xp
      · simpa [summand,zero,X] using (phase a zero).le)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];rfl
  change ‖singleFT ψ (fun x ↦ (oppositePhysicalKernel F h (y x):ℂ)) v‖≤X/q
  rw [eq,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left bound (sq_nonneg q⁻¹)).trans_eq (by field_simp [qp.ne'])

end DimensionGrowth
