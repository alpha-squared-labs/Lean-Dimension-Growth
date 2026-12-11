/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.ScalarSums
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.ScalarSums
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree

/-! Elementary Fourier sums for a split rank-one determinant section.
When one binary displacement vanishes and the matrix frequency is a
nonzero tensor, the two deleted endpoints and the scalar exclusions
leave a punctured three-parameter chart. -/

@[expose] public noncomputable section
open Polynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

def segreSplitAxisOpen (Y V : Vec k 2) (z t : k) : Prop :=
  z≠0 ∧ t≠0 ∧ t≠1 ∧ z • V-t • Y≠0 ∧ z • V+(1-t) • Y≠0

def segreSplitAxisPhase (J D C z t : k) : k := z*J+t*D+t*(1-t)*C/z

private theorem quadraticRaySum (ψ : AddChar k ℂ) (nt : ψ≠1) (J D A : k)
    (active : J≠0 ∨ D≠0 ∨ A≠0) :
    ‖∑ z : k, ∑ u : k, ψ (z*(J+D*u-A*u^2)+A*u)‖ ≤ 2*residueSize k := by
  let P : Polynomial k := C J+C D*X-C A*X^2
  have nz : P≠0 := by
    intro zero
    have eq (i : ℕ) := congrArg (fun f : Polynomial k ↦ f.coeff i) zero
    rcases active with h|h|h
    · exact h (by simpa [P,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using eq 0)
    · exact h (by simpa [P,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using eq 1)
    · exact h (by simpa [P,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using eq 2)
  let roots := Finset.univ.filter (fun u : k ↦ J+D*u-A*u^2=0)
  have card : roots.card≤2 := by
    apply (card_le_degree_of_subset_roots (p:=P) (Z:=roots) (fun u hu ↦ (mem_roots nz).2 ?_)).trans
    · dsimp [P];compute_degree
    · simpa [P,IsRoot] using (Finset.mem_filter.mp hu).2
  have collapse (u : k) : (∑ z : k, ψ (z*(J+D*u-A*u^2)+A*u)) =
      (if u∈roots then (Fintype.card k:ℂ) else 0)*ψ (A*u) := by
    simp only [AddChar.map_add_eq_mul,←Finset.sum_mul,mul_comm _ (J+D*u-A*u^2),sum_char_mul ψ nt]
    simp [roots]
  rw [Finset.sum_comm]
  simp_rw [collapse]
  apply (norm_sum_le ..).trans
  calc
    _ = ∑ u : k, if u∈roots then (Fintype.card k:ℝ) else 0 := Finset.sum_congr rfl fun u _ ↦ by
      split_ifs <;> simp [AddChar.norm_apply]
    _ = (roots.card:ℝ)*Fintype.card k := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card) (Nat.cast_nonneg _)

private theorem segreSplitAxis_openError (ψ : AddChar k ℂ) (Y V : Vec k 2) (ny : Y≠0)
    (z : k) (nz : z≠0) (f : k → k) :
    ‖(∑ t : k, if segreSplitAxisOpen Y V z t then ψ (f t) else 0)-∑ t : k, ψ (f t)‖≤4 := by
  obtain ⟨i,ni⟩ := Function.ne_iff.mp ny
  change Y i≠0 at ni
  let c := z*V i/Y i
  let bad : Finset k := {0,1,c,c+1}
  have keep (t : k) (out : t∉bad) : segreSplitAxisOpen Y V z t := by
    have room : t≠0 ∧ t≠1 ∧ t≠c ∧ t≠c+1 := by simpa [bad] using out
    have prod : c*Y i=z*V i := div_mul_cancel₀ _ ni
    refine ⟨nz,room.1,room.2.1,?_,?_⟩
    · intro zero
      have eq : z*V i-t*Y i=0 := congrFun zero i
      exact room.2.2.1 (mul_right_cancel₀ ni ((sub_eq_zero.mp eq).symm.trans prod.symm))
    · intro zero
      have eq : z*V i+(1-t)*Y i=0 := congrFun zero i
      exact room.2.2.2 (mul_right_cancel₀ ni (by linear_combination -eq-prod))
  rw [←Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ t : k, if t∈bad then (1:ℝ) else 0 := Finset.sum_le_sum fun t _ ↦ by
      by_cases hit : t∈bad
      · split_ifs <;> simp_all [AddChar.norm_apply]
      · simp [hit,keep t hit]
    _ = (bad.card:ℝ) := by simp
    _ ≤ 4 := by exact_mod_cast (Finset.card_le_four : bad.card≤4)

/-- The two-variable masked phase saves a full residue-field factor
as soon as one of its three linear coefficients is nonzero. -/
theorem segreSplitAxis_quadraticSum (ψ : AddChar k ℂ) (nt : ψ≠1) (Y V : Vec k 2) (ny : Y≠0)
    (J D C : k) (active : J≠0 ∨ D≠0 ∨ C≠0) :
    ‖∑ z : k, ∑ t : k, if segreSplitAxisOpen Y V z t then ψ (segreSplitAxisPhase J D C z t) else 0‖≤7*residueSize k := by
  let q := residueSize k
  let L (z : k) := ∑ u : k,ψ (z*(J+D*u-C*u^2)+C*u)
  let S (z : k) := ∑ t : k, if segreSplitAxisOpen Y V z t then ψ (segreSplitAxisPhase J D C z t) else 0
  have diff (z : k) : ‖S z-L z‖ ≤ if z=0 then q else 4 := by
    by_cases zero : z=0
    · subst z
      rw [show S 0=0 from by simp [S,segreSplitAxisOpen],zero_sub,norm_neg,ite_eq_left rfl]
      exact (norm_sum_le ..).trans (by simp [q,residueSize,AddChar.norm_apply])
    rw [ite_eq_right zero]
    have changeVar : (∑ t : k,ψ (segreSplitAxisPhase J D C z t))=L z := by
      rw [←Equiv.sum_comp (Equiv.mulLeft₀ z zero)]
      apply Finset.sum_congr rfl
      intro u _
      apply congrArg ψ
      change segreSplitAxisPhase J D C z (z*u)=_
      unfold segreSplitAxisPhase
      field_simp
      ring
    rw [←changeVar]
    exact segreSplitAxis_openError ψ Y V ny z zero _
  have err : ‖(∑ z,S z)-∑ z,L z‖≤5*q := by
    rw [←Finset.sum_sub_distrib]
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum (fun z _ ↦ diff z)).trans
    calc
      _ ≤ ∑ z : k, ((if z=0 then q else 0)+4) := Finset.sum_le_sum fun z _ ↦ by
        split_ifs <;> linarith
      _ = 5*q := by simp [Finset.sum_add_distrib,q,residueSize];ring
  change ‖∑ z,S z‖≤7*q
  calc
    _ = ‖((∑ z,S z)-∑ z,L z)+∑ z,L z‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le ..
    _ ≤ _ := by linarith [show ‖∑ z,L z‖≤2*q from quadraticRaySum ψ nt J D C active]

/-- The independent binary scale contributes exactly the punctured
linear character sum. The only potentially large frequencies have
U = J = D = C = 0. -/
theorem segreSplitAxis_nonconstant (ψ : AddChar k ℂ) (nt : ψ≠1) (Y V : Vec k 2) (ny : Y≠0)
    (U J D C : k) (active : U≠0 ∨ J≠0 ∨ D≠0 ∨ C≠0) :
    ‖∑ s : k, ∑ z : k, ∑ t : k, if s≠0 ∧ segreSplitAxisOpen Y V z t then
      ψ (s*U+segreSplitAxisPhase J D C z t) else 0‖≤7*(residueSize k)^2 := by
  let S := ∑ z : k, ∑ t : k, if segreSplitAxisOpen Y V z t then ψ (segreSplitAxisPhase J D C z t) else 0
  let q := residueSize k
  have qp : 0≤q := Nat.cast_nonneg _
  let P := ∑ s : k, if s≠0 then ψ (s*U) else 0
  have factor : (∑ s : k, ∑ z : k, ∑ t : k, if s≠0 ∧ segreSplitAxisOpen Y V z t then
      ψ (s*U+segreSplitAxisPhase J D C z t) else 0)=P*S := by
    unfold P S
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp_all [AddChar.map_add_eq_mul]
  have basic (z : k) : ‖∑ t : k, if segreSplitAxisOpen Y V z t then ψ (segreSplitAxisPhase J D C z t) else 0‖≤q :=
    (norm_sum_le ..).trans (by calc
      _ ≤ ∑ _ : k, (1:ℝ) := Finset.sum_le_sum fun t _ ↦ by split_ifs <;> simp [AddChar.norm_apply]
      _ = _ := by simp [q,residueSize])
  have trivial : ‖S‖≤q^2 := (norm_sum_le ..).trans ((Finset.sum_le_sum (fun z _ ↦ basic z)).trans_eq (by simp [q,residueSize,pow_two]))
  rw [factor,norm_mul]
  rcases active with nu|tail
  · have allz : (∑ s : k,ψ (s*U))=0 := by simp only [mul_comm _ U,sum_char_mul ψ nt,ite_eq_right nu]
    have eq : P+1=0 := calc
      _ = ∑ s : k, ((if s≠0 then ψ (s*U) else 0)+(if s=0 then 1 else 0)) := by simp [Finset.sum_add_distrib,P]
      _ = ∑ s : k, ψ (s*U) := Finset.sum_congr rfl fun s _ ↦ by by_cases h : s=0 <;> simp [h]
      _ = 0 := allz
    rw [show P= -1 from eq_neg_of_add_eq_zero_left eq,norm_neg,norm_one,one_mul]
    linarith [sq_nonneg q]
  · have pc : ‖P‖≤q := (norm_sum_le ..).trans (by calc
        _ ≤ ∑ _ : k,(1:ℝ) := Finset.sum_le_sum fun s _ ↦ by split_ifs <;> simp [AddChar.norm_apply]
        _ = _ := by simp [q,residueSize])
    calc
      _ ≤ q*(7*q) := mul_le_mul pc (segreSplitAxis_quadraticSum ψ nt Y V ny J D C tail) (norm_nonneg _) qp
      _ = _ := by ring

end DimensionGrowth
