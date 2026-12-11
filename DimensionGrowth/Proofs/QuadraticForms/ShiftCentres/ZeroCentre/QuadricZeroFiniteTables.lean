/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreRankTwo

/-! Adding a bounded finite collection of independently supported rows. -/

public noncomputable section
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {n b d : ℕ}

theorem fitsFifth.monoConstant {G : Vec k (n+n) → ℂ} {C D : ℝ} (h : fitsFifth G C b) (le : C ≤ D) :
    fitsFifth G D b := by
  obtain ⟨A,len,budget,S,cs,cover⟩ := h
  refine ⟨A,len,budget,S,cs,?_⟩
  intro x
  obtain ⟨a,mem,hit,upper⟩ := cover x
  exact ⟨a,mem,hit,upper.trans (mul_le_mul_of_nonneg_right le
    (Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card k)) _))⟩

theorem fitsFifth_add_finite {ι : Type} (D : Finset ι) {G : Vec k (n+n) → ℂ} (H : ι → Vec k (n+n) → ℂ)
    {C : ℝ} (nonneg : 0 ≤ C) (base : fitsFifth G C d) (each : ∀ i ∈ D, fitsFifth (H i) 1 b) :
    fitsFifth (fun x ↦ G x+∑ i ∈ D,H i x) (C+D.card) (d+D.card*b) := by
  classical
  induction D using Finset.induction_on with
  | empty => simpa using base
  | insert a D fresh ih =>
    have old := ih (fun i hi ↦ each i (Finset.mem_insert_of_mem hi))
    have combined := fitsFifth_add (show 0≤C+(D.card:ℝ) by positivity) (by norm_num : (0:ℝ)≤1) old
      (each a (Finset.mem_insert_self a D))
    simp only [Finset.sum_insert fresh,Finset.card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one,
      Nat.add_mul,Nat.one_mul]
    simpa only [add_assoc,add_left_comm,add_comm] using combined

end DimensionGrowth
