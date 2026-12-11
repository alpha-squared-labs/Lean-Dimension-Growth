/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilRayKloosterman
import Mathlib.Tactic

/-! On a rational source ray, choose output coordinates carrying the
first quadratic value to (1,0). The two endpoint equations now have
a unique pair of scalars away from the pole and the origin. Their
three nonvanishing constraints delete at most four parameters, or
delete the whole ray. -/

@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- Contribution from a nonzero ray parameter and two actual scalars;
the second quadratic endpoint has coordinates (s²+gs+h,ds+e). -/
def binaryPencilRayTerm (ψ : AddChar k ℂ) (g h d e m a c j w s b r : k) : ℂ :=
  if s≠0 ∧ b*r*(b+r)≠0 ∧ b*s^2+r*(s^2+g*s+h)=m ∧ r*(d*s+e)=a then
    ψ (r*(c*(s^2+g*s+h)+j*(d*s+e))+w*s) else 0

private theorem eliminated [Fintype k] (ψ : AddChar k ℂ) (g h d e m a c j w s : k) (na : a≠0) :
    (∑ b : k,∑ r : k,binaryPencilRayTerm ψ g h d e m a c j w s b r)=
      if s≠0 ∧ d*s+e≠0 ∧ m*(d*s+e)-a*(s^2+g*s+h)≠0 ∧ m*(d*s+e)-a*(g*s+h)≠0 then
        ψ ((a*c*s^2+a*(c*g+j*d)*s+a*(c*h+j*e))/(d*s+e)+w*s) else 0 := by
  by_cases zs : s=0
  · simp [binaryPencilRayTerm,zs]
  by_cases zd : d*s+e=0
  · simp [binaryPencilRayTerm,zd,Ne.symm na]
  let D := d*s+e
  let T := s^2+g*s+h
  let R := a/D
  let B := (m-R*T)/s^2
  have unit : s^2*D≠0 := mul_ne_zero (pow_ne_zero 2 zs) zd
  have rEq : R*D=a := div_mul_cancel₀ _ zd
  have bEq : B*s^2+R*T=m := by dsimp only [B]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 zs)]; abel
  have bScale : B*(s^2*D)=m*D-a*T := by linear_combination D*bEq-T*rEq
  have brScale : (B+R)*(s^2*D)=m*D-a*(g*s+h) := by
    dsimp only [T] at bEq
    linear_combination D*bEq-(g*s+h)*rEq
  have nB : B≠0 ↔ m*D-a*T≠0 := by rw [←bScale,mul_ne_zero_iff]; simp [unit]
  have nBR : B+R≠0 ↔ m*D-a*(g*s+h)≠0 := by rw [←brScale,mul_ne_zero_iff]; simp [unit]
  have nR : R≠0 := div_ne_zero na zd
  have solve (b r : k) (conditions : b*s^2+r*T=m ∧ r*D=a) : b=B ∧ r=R := by
    have rr := mul_right_cancel₀ zd (conditions.2.trans rEq.symm)
    exact ⟨mul_right_cancel₀ (pow_ne_zero 2 zs) (add_right_cancel (rr ▸ conditions.1.trans bEq.symm)),rr⟩
  let val : ℂ := if m*D-a*T≠0 ∧ m*D-a*(g*s+h)≠0 then
    ψ ((a*c*s^2+a*(c*g+j*d)*s+a*(c*h+j*e))/D+w*s) else 0
  have point (b r : k) : binaryPencilRayTerm ψ g h d e m a c j w s b r=
      if B=b then if R=r then val else 0 else 0 := by
    by_cases coords : b*s^2+r*T=m ∧ r*D=a
    · obtain ⟨rfl,rfl⟩ := solve b r coords
      have phase : R*(c*T+j*D)=(a*c*s^2+a*(c*g+j*d)*s+a*(c*h+j*e))/D := by
        apply (eq_div_iff zd).mpr
        dsimp only [T,D] at rEq ⊢
        linear_combination (c*(s^2+g*s+h)+j*(d*s+e))*rEq
      change (if s≠0 ∧ B*R*(B+R)≠0 ∧ B*s^2+R*T=m ∧ R*D=a then ψ (R*(c*T+j*D)+w*s) else 0)=_
      have kept : (s≠0 ∧ B*R*(B+R)≠0 ∧ B*s^2+R*T=m ∧ R*D=a) ↔
          m*D-a*T≠0 ∧ m*D-a*(g*s+h)≠0 := by
        rw [mul_ne_zero_iff,mul_ne_zero_iff,nB,nBR]
        tauto
      simp only [kept,phase,ite_true,val]
    · have distinct : ¬(B=b ∧ R=r) := fun h ↦ coords (h.1 ▸ h.2 ▸ ⟨bEq,rEq⟩)
      change (if s≠0 ∧ b*r*(b+r)≠0 ∧ b*s^2+r*T=m ∧ r*D=a then _ else 0)=_
      rw [ite_eq_right (fun h ↦ coords h.2.2)]
      by_cases eb : B=b
      · rw [ite_eq_left eb,ite_eq_right (fun er ↦ distinct ⟨eb,er⟩)]
      · rw [ite_eq_right eb]
  have inner (b : k) : (∑ r : k, if B=b then if R=r then val else 0 else 0) =
      if B=b then val else 0 := by by_cases eq : B=b <;> simp [eq]
  simp_rw [point,inner]
  rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
  simp [val,D,T,zs,zd]

/-- A good rational ray costs at most 2√q+4 with the original three
nonzero scalar conditions. The pole condition is precisely geometric
base-point-freeness at its unique collision with the first output line. -/
theorem binaryPencil_goodRay_bound [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (g h d e m a c j w : k) (nd : d≠0) (na : a≠0) (nc : c≠0)
    (noBasePoint : (-e/d)^2+g*(-e/d)+h≠0) :
    ‖∑ s : k,∑ b : k,∑ r : k,binaryPencilRayTerm ψ g h d e m a c j w s b r‖ ≤
      2*Real.sqrt (residueSize k)+4 := by
  simp_rw [eliminated ψ g h d e m a c j w _ na]
  let P : Polynomial k := Polynomial.C (-a)*Polynomial.X^2+
    Polynomial.C (m*d-a*g)*Polynomial.X+Polynomial.C (m*e-a*h)
  let Q : Polynomial k := Polynomial.C (m*d-a*g)*Polynomial.X+Polynomial.C (m*e-a*h)
  have evP (s : k) : P.eval s=m*(d*s+e)-a*(s^2+g*s+h) := by simp [P]; ring
  have evQ (s : k) : Q.eval s=m*(d*s+e)-a*(g*s+h) := by simp [Q]; ring
  by_cases flat : Q=0
  · have van (s : k) : m*(d*s+e)-a*(g*s+h)=0 := (evQ s).symm.trans (by rw [flat,Polynomial.eval_zero])
    simp only [van,ne_self_iff_false,and_false,ite_false,Finset.sum_const_zero,norm_zero]
    positivity
  have degP : P.natDegree=2 := Polynomial.natDegree_quadratic (neg_ne_zero.mpr na)
  have proper : P≠0 := fun z ↦ by simp [z] at degP
  have degQ : Q.natDegree≤1 := by dsimp [Q]; compute_degree
  let deleted := insert (0:k) (P.roots.toFinset∪Q.roots.toFinset)
  have card : deleted.card≤4 := by
    have large := (Multiset.toFinset_card_le P.roots).trans (P.card_roots'.trans degP.le)
    have small := (Multiset.toFinset_card_le Q.roots).trans (Q.card_roots'.trans degQ)
    exact (Finset.card_insert_le ..).trans (by
      have := Finset.card_union_le P.roots.toFinset Q.roots.toFinset
      omega)
  have mask (s : k) : (s≠0 ∧ d*s+e≠0 ∧ m*(d*s+e)-a*(s^2+g*s+h)≠0 ∧ m*(d*s+e)-a*(g*s+h)≠0) ↔
      d*s+e≠0 ∧ s∉deleted := by
    simp only [deleted,Finset.mem_insert,Finset.mem_union,Multiset.mem_toFinset,Polynomial.mem_roots proper,
      Polynomial.mem_roots flat,Polynomial.IsRoot,evP,evQ]
    tauto
  have pole : a*c*(-e/d)^2+a*(c*g+j*d)*(-e/d)+a*(c*h+j*e)≠0 := by
    have eq : d*(-e/d)+e=0 := by field_simp; ring
    have value : a*c*(-e/d)^2+a*(c*g+j*d)*(-e/d)+a*(c*h+j*e)=
        a*c*((-e/d)^2+g*(-e/d)+h) := by linear_combination a*j*eq
    rw [value]
    exact mul_ne_zero (mul_ne_zero na nc) noBasePoint
  simp_rw [mask]
  exact (binaryPencil_rayKloosterman ψ nt odd _ _ _ d e w nd pole deleted).trans
    (add_le_add le_rfl (by exact_mod_cast card))

end DimensionGrowth
