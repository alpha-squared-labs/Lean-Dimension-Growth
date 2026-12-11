/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilVectorRay
import Mathlib.Tactic

/-! Direct counting on each of the exceptional rational affine rays.
The binary output determinant is linear in the radial parameter after
the first value has been extracted. A singular system contributes at
most q scalar pairs and occurs at most once. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

private theorem sum_firstScalar (ψ : AddChar k ℂ) (U V P M c : Vec k 2) (w s r : k) (unit : U≠0) :
    ‖∑ b : k,binaryPencilVectorRayTerm ψ U V P M c w s b r‖≤1 := by
  by_cases zero : s=0
  · simp [binaryPencilVectorRayTerm,zero]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp unit
  have dn : s^2*U j≠0 := mul_ne_zero (pow_ne_zero 2 zero) (show U j≠0 from hj)
  let T := binaryPencilRayValue U V P s
  let B := (M j-r*T j)/(s^2*U j)
  rw [Finset.sum_eq_single B]
  · unfold binaryPencilVectorRayTerm
    split_ifs <;> simp [AddChar.norm_apply]
  · intro b _ ne
    apply ite_eq_right
    intro hit
    have eq : b*(s^2*U j)+r*T j=M j := congrFun hit.2.2 j
    exact ne ((eq_div_iff dn).mpr (eq_sub_of_add_eq eq))
  · simp

omit [Fintype k] in
private theorem wedgeEquation (U V P M : Vec k 2) (b r s : k)
    (eq : b • (s^2 • U)+r • binaryPencilRayValue U V P s=M) :
    r*(s*binaryPencilWedge U V+binaryPencilWedge U P)=binaryPencilWedge U M := by
  have comp (j : Fin 2) : b*(s^2*U j)+r*(s^2*U j+s*V j+P j)=M j := congrFun eq j
  unfold binaryPencilWedge
  linear_combination U 0*comp 1-U 1*comp 0

/-- A generic bound (2q) on a single affine ray. It also applies at
zero target and to a vanishing scalar-phase coefficient. -/
theorem binaryPencil_vectorBadRay (ψ : AddChar k ℂ) (U V P M c : Vec k 2) (w : k)
    (unit : U≠0) (transverse : binaryPencilWedge U V≠0 ∨ binaryPencilWedge U P≠0) :
    ‖∑ s : k,∑ b : k,∑ r : k,binaryPencilVectorRayTerm ψ U V P M c w s b r‖ ≤ 2*residueSize k := by
  let d := binaryPencilWedge U V
  let e := binaryPencilWedge U P
  let a := binaryPencilWedge U M
  let q := residueSize k
  let collision := Finset.univ.filter fun s : k ↦ s*d+e=0
  have card : collision.card≤1 := by
    apply Finset.card_le_one.mpr
    intro s hs t ht
    have zs := (Finset.mem_filter.mp hs).2
    have zt := (Finset.mem_filter.mp ht).2
    rcases transverse with hd|he
    · exact mul_right_cancel₀ hd (add_right_cancel (zs.trans zt.symm))
    by_cases hd : d=0
    · exact (he (by simpa [hd] using zs)).elim
    exact mul_right_cancel₀ hd (add_right_cancel (zs.trans zt.symm))
  let term (s r b : k) := binaryPencilVectorRayTerm ψ U V P M c w s b r
  let S (s : k) := ∑ r : k, ∑ b : k,term s r b
  have single (s r : k) : ‖∑ b : k,term s r b‖≤1 := sum_firstScalar ψ U V P M c w s r unit
  have rough (s : k) : ‖S s‖≤q := by
    apply (norm_sum_le ..).trans
    exact (Finset.sum_le_sum (fun r _ ↦ single s r)).trans_eq (by simp [q,residueSize])
  have fine (s : k) (off : s∉collision) : ‖S s‖≤1 := by
    have dn : s*d+e≠0 := fun z ↦ off (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩)
    unfold S
    rw [Finset.sum_eq_single (a/(s*d+e))]
    · exact single s _
    · intro r _ nr
      apply Finset.sum_eq_zero
      intro b _
      apply ite_eq_right
      intro h
      exact nr ((eq_div_iff dn).mpr (wedgeEquation U V P M b r s h.2.2))
    · simp
  have swap (s : k) : (∑ b : k,∑ r : k,binaryPencilVectorRayTerm ψ U V P M c w s b r)=S s := Finset.sum_comm
  simp_rw [swap]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ s : k, ((if s∈collision then q else 0)+1) := Finset.sum_le_sum (fun s _ ↦ by
      by_cases hit : s∈collision
      · simp only [hit,ite_true]; linarith [rough s]
      · simpa [hit] using fine s hit)
    _ = collision.card*q+q := by simp [Finset.sum_add_distrib,q,residueSize,nsmul_eq_mul]
    _ ≤ _ := by
      have scale : (collision.card:ℝ)*q≤1*q :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card) (Nat.cast_nonneg _)
      change _≤2*q
      linarith

end DimensionGrowth
