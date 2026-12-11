/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.BinaryMomentPolars

/-! A rank-two system of binary quadrics has at most one rational
projective base point. If present, its multiples are the entire fibre. -/

public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {N : ℕ}

/-- If one nonzero common root has been found, the complete zero fibre
over the ground field is that vector line. -/
theorem quadricZeroLine_commonRoots (Q : Fin N → Poly k 2) (hom : ∀ i, (Q i).IsHomogeneous 2)
    (rank : 2 ≤ finrank k (Submodule.span k (Set.range Q))) (g : Vec k 2) (ng : g ≠ 0)
    (root : ∀ i, eval g (Q i)=0) (z : Vec k 2) :
    (∀ i, eval z (Q i)=0) ↔ ∃ a : k, a • g=z := by
  constructor
  · intro all
    let J := (binaryMomentRows Q).mulVecLin
    have dim : finrank k J.ker ≤ 1 := by
      have dims := J.finrank_range_add_finrank_ker
      have good := binaryMomentRows_rank Q hom rank
      rw [show finrank k (LinearMap.range J)=(binaryMomentRows Q).rank from Matrix.finrank_range_mulVecLin _,
        finrank_fin_fun] at dims
      omega
    have mem (x : Vec k 2) (hx : ∀ i, eval x (Q i)=0) : binaryMomentValue x ∈ J.ker :=
      funext fun i ↦ (binaryMomentRows_eval Q hom x i).symm.trans (hx i)
    obtain ⟨w,gen⟩ := finrank_le_one_iff.mp dim
    obtain ⟨r,rg⟩ := gen ⟨_,mem g root⟩
    obtain ⟨s,sz⟩ := gen ⟨_,mem z all⟩
    have hr : r • w.val = binaryMomentValue g := congrArg Subtype.val rg
    have hs : s • w.val = binaryMomentValue z := congrArg Subtype.val sz
    have nr : r ≠ 0 := by
      intro e
      have zg : binaryMomentValue g=0 := by simpa [e] using hr.symm
      have g₀ : g 0^2=0 := congrFun zg 0
      have g₁ : g 1^2=0 := congrFun zg 2
      exact ng (funext fun i ↦ by fin_cases i <;> first | exact sq_eq_zero_iff.mp g₀ | exact sq_eq_zero_iff.mp g₁)
    have scale : (s/r) • binaryMomentValue g=binaryMomentValue z := by
      rw [←hr,smul_smul,div_mul_cancel₀ _ nr,hs]
    have a : (s/r)*g 0^2=z 0^2 := congrFun scale 0
    have b : (s/r)*(g 0*g 1)=z 0*z 1 := congrFun scale 1
    have c : (s/r)*g 1^2=z 1^2 := congrFun scale 2
    have square : (g 0*z 1-g 1*z 0)^2=0 := by
      linear_combination -(g 0)^2*c+2*g 0*g 1*b-(g 1)^2*a
    have wedge := sub_eq_zero.mp (sq_eq_zero_iff.mp square)
    by_cases h : g 0=0
    · have h' : g 1 ≠ 0 := fun e ↦ ng (funext fun i ↦ by fin_cases i <;> simp [h,e])
      have z₀ : z 0=0 := (mul_eq_zero.mp (by simpa [h] using wedge.symm : g 1*z 0=0)).resolve_left h'
      exact ⟨z 1/g 1, funext fun i ↦ by fin_cases i <;> simp [h,h',z₀]⟩
    · refine ⟨z 0/g 0,funext fun i ↦ ?_⟩
      fin_cases i
      · simp [h]
      · change (z 0/g 0)*g 1=z 1
        field_simp
        linear_combination -wedge
  · rintro ⟨a,rfl⟩ i
    rw [(hom i).eval_smul,root,mul_zero]

end DimensionGrowth
