/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.SeparatedPacking
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import Mathlib.Tactic

/-! Centres in affine fibres and the count of short differences. -/
@[expose] public noncomputable section
open NumberField Module
namespace DimensionGrowth.SharpNear

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {B R : ℝ}

def separated (C : Submodule K (Vec K n)) (R : ℝ) (S : Set (Vec K n)) :=
  ∀ x ∈ S, ∀ y ∈ S, x-y ∈ C → x-y ∈ integralBox K n R → x = y

theorem centres (C : Submodule K (Vec K n)) (S : Set (Vec K n)) (R : ℝ) (fin : S.Finite) :
    ∃ T ⊆ S, separated C R T ∧
      ∀ x ∈ S, x ∉ T → ∃ y ∈ T, x-y ∈ C ∧ x-y ∈ integralBox K n R := by
  classical
  let family := {T : Set (Vec K n) | T ⊆ S ∧ separated C R T}
  have finite : family.Finite := fin.powerset.subset fun _ ht ↦ ht.1
  obtain ⟨T,⟨sub,sep⟩,maxi⟩ := finite.exists_maximal ⟨∅,Set.empty_subset _,by simp [separated]⟩
  refine ⟨T,sub,sep,?_⟩
  intro x hx miss
  by_contra! far
  have new : insert x T ∈ family := by
    refine ⟨Set.insert_subset hx sub,?_⟩
    intro a ha b hb dir near
    rcases ha with rfl|ha <;> rcases hb with hb|hb
    · exact hb.symm
    · exact (far b hb dir near).elim
    · subst b
      apply (far a ha (by simpa using C.neg_mem dir) _).elim
      rw [←neg_sub]
      refine ⟨fun i ↦ (near.1 i).neg,fun i v ↦ ?_⟩
      rw [Pi.neg_apply, show v (-((a-x) i)) = v ((a-x) i) from v.val.map_neg _]
      exact near.2 i v
    · exact sep a ha b hb dir near
  exact miss (maxi new (Set.subset_insert ..) (Set.mem_insert ..))

def diffConst (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  (((8:ℝ)^finrank ℚ K)^n)*((n.factorial : ℝ)^finrank ℚ K*2^n)

theorem diffPos (K : Type) [Field K] [NumberField K] (n : ℕ) : 0 < diffConst K n := by
  have := Nat.factorial_pos n
  unfold diffConst
  positivity

theorem shortCount (A : Submodule K (Vec K n)) (hr : 1 ≤ R) :
    let U := integralBoxSpan A R
    CardBound ((A : Set _) ∩ integralBox K n R)
      (diffConst K n*(R^finrank K U/planeHeight U)) := by
  intro U
  have id : integralBoxSpan U R = U := by
    refine le_antisymm (integralBoxSpan_le ..) (Submodule.span_le.mpr ?_)
    exact fun _ hx ↦ Submodule.subset_span ⟨Submodule.subset_span hx,hx.2⟩
  have above (i : Fin (finrank K U)) : relMinimum U (i.val+1) ≤ R :=
    relMinimum_le_of_rank U (zero_le_one.trans hr) (by rw [id]; exact i.isLt)
  refine ((translatedBox_above_minima U 0 hr above).subset ?_).weaken ?_
  · intro x hx
    exact ⟨show x-0 ∈ U by simpa using (show x ∈ U from Submodule.subset_span hx),hx.2⟩
  · have ph : 0 < planeHeight U := zero_lt_one.trans_le (Height.one_le_mulHeight _)
    have pos : 0 < ∏ i : Fin (finrank K U), relMinimum U (i.val+1) :=
      Finset.prod_pos fun i _ ↦ zero_lt_one.trans_le (relMinimum_one_le U (by omega) i.isLt)
    unfold diffConst
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ pos ph).mpr
    exact (mul_le_mul_of_nonneg_left (planeHeight_le_minima U) (by positivity :
      0 ≤ R^finrank K U)).trans_eq (by ring)

end DimensionGrowth.SharpNear
