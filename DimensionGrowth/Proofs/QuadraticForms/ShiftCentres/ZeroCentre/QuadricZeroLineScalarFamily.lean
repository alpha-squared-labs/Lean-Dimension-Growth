/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreStrata

/-! Translating a fixed-scalar bound to two original-grid rows. The
second row is charged only when two actually included scalars differ. -/

public noncomputable section
namespace DimensionGrowth

theorem fitsFifth_scalarFamily {k : Type} [Field k] [Fintype k] {n b : ℕ} (β C : ℝ) (j i : ℕ)
    (nonneg : 0 ≤ C) (positive : 0 < j) (lt : j < i) (base : 0 ≤ 5*(n:ℝ)-16)
    (first : 6*β-j ≤ 5*(n:ℝ)-16) (second : 6*(β+1)-i ≤ 5*(n:ℝ)-16)
    (S T : Set (Vec (Alg k) (n+n))) (V : Vec k (n+n) → Finset k) (f : Vec k (n+n) → k → ℂ)
    (cS : complexity S b) (dS : codimAtLeast S j) (cT : complexity T b) (dT : codimAtLeast T i)
    (each : ∀ x u, u∈V x → ‖f x u‖ ≤ C*(residueSize k)^β)
    (one : ∀ x u, u∈V x → geomGrid S x)
    (two : ∀ x u v, u≠v → u∈V x → v∈V x → geomGrid T x) :
    fitsFifth (fun x ↦ ∑ u ∈ V x, f x u) C ((n+n)+b+3) := by
  classical
  let Q := residueSize k
  have pos : 0 < Q := Nat.cast_pos.mpr Fintype.card_pos
  apply fitsFifth_twoSupports (β,j) (β+1,i) C nonneg positive lt base first second S T _ cS dS cT dT
  · intro x
    calc
      _ ≤ ∑ u ∈ V x, ‖f x u‖ := norm_sum_le ..
      _ ≤ ∑ _u ∈ V x, C*Q^β := Finset.sum_le_sum (each x)
      _ = ((V x).card:ℝ)*(C*Q^β) := by simp
      _ ≤ Q*(C*Q^β) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg nonneg (Real.rpow_nonneg pos.le _))
        change ((V x).card:ℝ) ≤ (Fintype.card k:ℝ)
        exact_mod_cast Finset.card_le_univ (V x)
      _ = _ := by rw [mul_left_comm,mul_comm Q (Q^β),←Real.rpow_add_one pos.ne']
  · intro x away
    rcases (V x).eq_empty_or_nonempty with empty | ⟨u,hu⟩
    · rw [empty,Finset.sum_empty,norm_zero]; exact mul_nonneg nonneg (Real.rpow_nonneg pos.le _)
    rw [Finset.sum_eq_single_of_mem u hu]
    · exact each x u hu
    · intro t ht ne; exact (away (two x t u ne ht hu)).elim
  · intro x away
    exact Finset.sum_eq_zero fun u hu ↦ (away (one x u hu)).elim

end DimensionGrowth
