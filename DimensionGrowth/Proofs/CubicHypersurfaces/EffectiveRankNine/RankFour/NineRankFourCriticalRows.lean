/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourRatioRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourMarkedPlane

/-! The regular contribution outside the remaining free original parameters.
There the translated tangent line is totally isotropic and the two scalar
endpoint identities F(h) = w⋅h = 0 hold simultaneously. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.NineRankFour
open Pencil

def critical {k : Type} [Field k] (F : Poly k 9) (M : Mat k 6) (B : Fin 6 → Poly k 3)
    (h w : Vec k 9) : Prop := free M B (front (n:=3) w) (back (m:=6) h) ∧ ¬varyingLift F M h w ∧
    eval h F=0 ∧ dot w h=0

theorem regular_outside_critical (projection : Claim.projectScalarStrata) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p₀<ringChar k →
    ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm → M.rank=4 →
    ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
    ∀ (C : Poly k 3),C.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s C) x t) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦ if critical F M B (front z) (back z) then 0
      else scalarPlaneAverage (quadricPhysicalPair F ψ (front z) (back z))) A b := by
  obtain ⟨A,b,p,nn,finite⟩ := finite_regular_rows projection
  obtain ⟨K,p',_,amp⟩ := varying_average
  let D := max K 38
  obtain ⟨R,e,q,rp,rows⟩ := free_middle_rows projection D (le_trans (by norm_num : (0:ℝ)≤38) (le_max_right ..))
  refine ⟨A+R,b+e,max (max p p') (max q 2),add_nonneg nn rp,?_⟩
  intro k _ _ _ _ char F hom M sym rank B bh ess C ch model ψ nt
  let P (z : Vec k (9+9)) := free M B (front (n:=3) (back z)) (back (m:=6) (front z)) ∧
    ¬critical F M B (front z) (back z)
  have right := rows k (by omega) F hom M sym rank B bh ess _ model ψ nt P (fun _ h ↦ h.1) (by
    intro z ⟨fr,alive⟩
    dsimp only
    rw [←quadricPhysical_regularAverage F ψ (front (n:=9) z) (back (m:=9) z)]
    by_cases vary : varyingLift F M (front z) (back z)
    · exact (amp k (by omega) F hom M sym rank B bh ess C ch model ψ nt _ _ vary).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have sig : eval (front z) F≠0 ∨ dot (back z) (front z)≠0 := by
      by_contra! none;exact alive ⟨fr,vary,none⟩
    exact (ratio_average F hom M sym rank B bh ess C ch model ψ nt (by omega) _ _ fr sig).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  have left := finite k (by omega) F hom M sym rank B bh ess _ model ψ nt
  apply (fitsFifth_add nn rp left right).of_norm_le
  intro z
  by_cases crit : critical F M B (front z) (back z)
  · rw [ite_eq_left crit,norm_zero];exact norm_nonneg _
  · by_cases fr : free M B (front (n:=3) (back z)) (back (m:=6) (front z))
    all_goals simp only [P,crit,fr,not_false_eq_true,true_and,false_and,ite_true,ite_false,zero_add,add_zero,
      quadricPhysical_regularAverage,le_refl]

end DimensionGrowth.NineRankFour
