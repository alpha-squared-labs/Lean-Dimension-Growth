/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicCubicCentres

/-! A large physical centre sum has a marked basepoint on one of its
four compatible normal lines with a large complete axial sum. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

theorem quadricConic_largeCentreLine {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] {N : ℕ}
    (large : 3<ringChar k) (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (V : QuadricConicFrame M B) (c : Poly k 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z c) x t)
    (marked : V.axis 0=0)
    (σ : k) (ns : σ≠0) (v : Vec k N) (l : Vec k 3) (b r : k) (ψ : AddChar k ℂ) (nt : ψ≠1) :
    ∀ K : ℝ,0≤K →
    4*K<‖∑ t : Vec k 3,if t 0≠0 ∧ (t 0+b≠0 ∧ t 0+r≠0) then quadricCentredRay F ψ σ v l t else 0‖ →
    ∃ z : Vec k 2,let t := V.coordinates.symm (Fin.cons 0 z)
      t 0≠0 ∧ K<‖∑ s : k,quadricCentredRay F ψ σ v l (t+s • V.axis)‖ := by
  intro K nn high
  by_contra! no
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
  have bound (z : Vec k 2) : ‖row z‖≤K := by
    have y (s : k) : (t z+s • V.axis) 0=t z 0 := by simp [marked]
    simp only [row,affine,f,y]
    by_cases hit : mask (t z 0)
    · simp only [hit,ite_true]
      exact le_of_not_gt (fun large ↦ no z ⟨hit.1,large⟩)
    · simpa only [hit,ite_false,sum_const_zero,norm_zero] using nn
  apply high.not_ge
  change ‖∑ x : Vec k 3,f x‖≤4*K
  rw [←E.sum_comp,Fintype.sum_prod_type]
  change ‖∑ z : Vec k 2,row z‖≤_
  rw [←sum_subset (subset_univ Y) (fun z _ miss ↦ dead z miss)]
  have sum := (norm_sum_le (s:=Y) (f:=row)).trans (sum_le_sum (fun z _ ↦ bound z))
  rw [sum_const,nsmul_eq_mul] at sum
  exact sum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cap) nn)

end DimensionGrowth
