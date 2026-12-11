/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicCubicLine
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicBinaryLevels

/-! Summing at most four axes with the two translated endpoint tests
gives the square-root bound for a complete original scalar pair. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

def QuadricConicFrame.axis {k : Type} [Field k] {N : ℕ} {M : Mat k N} {B : Fin N → Poly k 3}
    (V : QuadricConicFrame M B) : Vec k 3 := V.coordinates.symm (Fin.cons 1 0)

theorem quadricConic_cubicCentres_bound {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] {N : ℕ}
    (large : 3<ringChar k) (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (V : QuadricConicFrame M B)
    (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z c) x t)
    (marked : V.axis 0=0) (zero : ∀ i,eval V.axis (B i)=0) (leading : eval V.axis c≠0)
    (σ : k) (ns : σ≠0) (v : Vec k N) (l : Vec k 3) (b r : k) (ψ : AddChar k ℂ) (nt : ψ≠1) :
    ‖∑ t : Vec k 3,if t 0≠0 ∧ (t 0+b≠0 ∧ t 0+r≠0) then quadricCentredRay F ψ σ v l t else 0‖≤
      8*residueSize k^((N:ℝ)-M.rank/2+1/2) := by
  obtain ⟨Y,cap,covers⟩ := quadricConic_binaryLevels M sym B V σ ns v
  let E : (Vec k 2 × k) ≃ Vec k 3 := {
    toFun := fun z ↦ V.coordinates.symm (Fin.cons z.2 z.1)
    invFun := fun t ↦ (Fin.tail (V.coordinates t),V.coordinates t 0)
    left_inv := by rintro ⟨z,s⟩;simp
    right_inv := fun t ↦ by change V.coordinates.symm (Fin.cons (V.coordinates t 0) (Fin.tail (V.coordinates t)))=t;rw [Fin.cons_self_tail,V.coordinates.symm_apply_apply] }
  let t (z : Vec k 2) := V.coordinates.symm (Fin.cons 0 z)
  have affine (z : Vec k 2) (s : k) : E (z,s)=t z+s • V.axis := by
    apply V.coordinates.injective
    change V.coordinates (V.coordinates.symm (Fin.cons s z))=_
    rw [V.coordinates.apply_symm_apply,map_add,map_smul,show V.coordinates (t z)=Fin.cons 0 z from V.coordinates.apply_symm_apply _,
      show V.coordinates V.axis=Fin.cons 1 0 from V.coordinates.apply_symm_apply _]
    ext i
    cases i using Fin.cases <;> simp
  let mask (y : k) := y≠0 ∧ (y+b≠0 ∧ y+r≠0)
  let f (x : Vec k 3) := if mask (x 0) then quadricCentredRay F ψ σ v l x else 0
  let row (z : Vec k 2) := ∑ s : k,f (E (z,s))
  have dead (z : Vec k 2) (outside : z∉Y) : row z=0 := by
    apply sum_eq_zero
    intro s _
    by_cases keep : mask (E (z,s) 0)
    swap
    · exact ite_eq_right keep
    rw [show f (E (z,s))=_ from ite_eq_left keep]
    apply quadricCentredRay_vanish_of_incompatible F M sym B _ model ψ nt (by omega) σ ns v l _ keep.1
    intro hit
    exact outside (by simpa only [E,Equiv.coe_fn_mk,V.coordinates.apply_symm_apply,Fin.tail_cons] using covers _ hit)
  let q := residueSize k
  let α := (N:ℝ)-M.rank/2+1/2
  have bound (z : Vec k 2) : ‖row z‖≤2*q^α := by
    have y (s : k) : (t z+s • V.axis) 0=t z 0 := by simp [marked]
    simp only [row,affine,f,y]
    by_cases hit : mask (t z 0)
    · simp only [hit,ite_true]
      exact quadricConic_cubicLine_bound large F M sym B bh c ch model σ ns v l (t z) V.axis hit.1 marked zero leading ψ nt
    · simp only [hit,ite_false,sum_const_zero,norm_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  change ‖∑ x : Vec k 3,f x‖≤8*q^α
  rw [←E.sum_comp,Fintype.sum_prod_type]
  change ‖∑ z : Vec k 2,row z‖≤_
  rw [←sum_subset (subset_univ Y) (fun z _ miss ↦ dead z miss)]
  have sum := (norm_sum_le (s:=Y) (f:=row)).trans (sum_le_sum (fun z _ ↦ bound z))
  rw [sum_const,nsmul_eq_mul] at sum
  exact sum.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast cap : (Y.card:ℝ)≤4)
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (show 0≤q from Nat.cast_nonneg _) _))).trans_eq (by ring))

end DimensionGrowth
