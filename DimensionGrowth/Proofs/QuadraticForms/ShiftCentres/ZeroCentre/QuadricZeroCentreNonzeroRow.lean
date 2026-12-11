/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreSupport

/-! The bounded-U row of the quadric-span count in effective rank at least ten on the split model. The first
result records exact vanishing outside the output space. Two distinct
supported scalars already force both v and D to lie in that space. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] {N : ℕ}

theorem quadricZeroCentre_fixedU_outside_output (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2) (C : Vec k 3 → k)
    (d v : Vec k N) (p l : Vec k 3) (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (U : k)
    (keep : k → Vec k 2 → Prop) (W : Submodule k (Vec k N))
    (inside : ∀ z : Vec k 2, (fun i ↦ eval z (quadricZeroCentreRestriction B i)) ∈ W)
    (outside : v+U • quadricZeroCentreShift M B d p ∉ W) :
    quadricZeroCentreFixedUSum M B C d v p l ψ U keep=0 := by
  classical
  rw [quadricZeroCentre_fixedU_orthogonality M sym B hom C d v p l ψ hψ, mul_eq_zero]
  right
  apply Finset.sum_eq_zero
  intro ρ _
  apply Finset.sum_eq_zero
  intro z hz
  have eq : v+U • quadricZeroCentreShift M B d p+(U/(ρ*(1-ρ))) •
      (fun i ↦ eval z (quadricZeroCentreRestriction B i))=0 := (Finset.mem_filter.mp hz).2.2
  apply (outside _).elim
  rw [add_eq_zero_iff_eq_neg.mp eq]
  exact W.neg_mem (W.smul_mem _ (inside z))

/-- The whole nonzero scalar family has the fixed-U exponent if its
affine line is not contained in the output space. There can be at most
one compatible U, independently of the masks on the various rows. -/
theorem quadricZeroCentre_scalarFamily_off_output (hN : 1 ≤ N) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2)
    (rank : 2 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (C : Vec k 3 → k) (d v : Vec k N) (p l : Vec k 3) (ψ : AddChar k ℂ) (hψ : ψ ≠ 1)
    (V : Finset k) (nonzero : ∀ U ∈ V, U ≠ 0 ∧ v+U • quadricZeroCentreShift M B d p ≠ 0)
    (keep : k → k → Vec k 2 → Prop) (W : Submodule k (Vec k N))
    (inside : ∀ z : Vec k 2, (fun i ↦ eval z (quadricZeroCentreRestriction B i)) ∈ W)
    (outside : ¬(v ∈ W ∧ quadricZeroCentreShift M B d p ∈ W)) :
    ‖∑ U ∈ V, quadricZeroCentreFixedUSum M B C d v p l ψ U (keep U)‖ ≤
      4*(Fintype.card k:ℝ)^(N-1) := by
  classical
  let D := quadricZeroCentreShift M B d p
  by_cases supported : ∃ u ∈ V, v+u • D ∈ W
  · obtain ⟨u,hu,hit⟩ := supported
    rw [Finset.sum_eq_single_of_mem u hu]
    · exact quadricZeroCentre_fixedU_nonzero_bound hN M sym B hom rank C d v p l ψ hψ u
        (nonzero u hu).1 (nonzero u hu).2 (keep u)
    · intro t _ h
      exact quadricZeroCentre_fixedU_outside_output M sym B hom C d v p l ψ hψ t (keep t) W inside
        (fun atT ↦ outside (quadricZeroCentre_twoScalars_in_output W v D h atT hit))
  · rw [Finset.sum_eq_zero (fun t ht ↦ quadricZeroCentre_fixedU_outside_output
        M sym B hom C d v p l ψ hψ t (keep t) W inside (fun atT ↦ supported ⟨t,ht,atT⟩)),norm_zero]
    positivity

end DimensionGrowth
