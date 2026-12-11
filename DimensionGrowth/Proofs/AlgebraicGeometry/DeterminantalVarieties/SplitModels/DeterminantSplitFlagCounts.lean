/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantKernelFlags
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Counts of the split kernel lines and planes that contain the
frequency image. For planes, passing to the dual turns containment
into a projective-line count in the annihilator. -/

@[expose] public noncomputable section
open Module
open scoped Classical LinearAlgebra.Projectivization
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

def determinantContainingFlags (R : Submodule k (Vec k 3)) (r : ℕ) : ℕ :=
  Nat.card {U : Submodule k (Vec k 3) // finrank k U=r ∧ R≤U}

theorem determinantContainingFlags_lines (R : Submodule k (Vec k 3)) :
    determinantContainingFlags R 1=if finrank k R=0 then Fintype.card k^2+Fintype.card k+1
      else if finrank k R=1 then 1 else 0 := by
  by_cases zero : finrank k R=0
  · obtain rfl := Submodule.finrank_eq_zero.mp zero
    rw [ite_eq_left zero]
    have all : determinantContainingFlags (⊥:Submodule k (Vec k 3)) 1=determinantKernelFlags (⊤:Submodule k (Vec k 3)) 1 := by
      simp [determinantContainingFlags,determinantKernelFlags]
    rw [all,determinantKernelFlags_lines,finrank_top,finrank_fin_fun]
    simp [Finset.sum_range_succ]
    omega
  rw [ite_eq_right zero]
  by_cases one : finrank k R=1
  · rw [ite_eq_left one,determinantContainingFlags,Nat.card_eq_one_iff_exists]
    refine ⟨⟨R,one,le_rfl⟩,fun u ↦ Subtype.ext ?_⟩
    exact (Submodule.eq_of_le_of_finrank_le u.2.2 (u.2.1.trans one.symm).le).symm
  rw [ite_eq_right one,determinantContainingFlags]
  let : IsEmpty {U : Submodule k (Vec k 3) // finrank k U=1 ∧ R≤U} := ⟨fun u ↦ by
    have le := Submodule.finrank_mono u.2.2
    rw [u.2.1] at le
    omega⟩
  simp

theorem determinantContainingFlags_planes (R : Submodule k (Vec k 3)) :
    determinantContainingFlags R 2=∑ i∈Finset.range (3-finrank k R), Fintype.card k^i := by
  let dual := Module.Dual k (Vec k 3)
  let e : {U : Submodule k (Vec k 3) // finrank k U=2 ∧ R≤U} ≃
      {L : Submodule k dual // finrank k L=1 ∧ L≤R.dualAnnihilator} := {
    toFun := fun u ↦ ⟨u.val.dualAnnihilator,by
      have h := Subspace.finrank_add_finrank_dualAnnihilator_eq u.val
      rw [u.2.1,finrank_fin_fun] at h
      change finrank k u.val.dualAnnihilator=1
      omega,Submodule.dualAnnihilator_anti u.2.2⟩
    invFun := fun d ↦ ⟨d.val.dualCoannihilator,by
      have h := Subspace.finrank_add_finrank_dualCoannihilator_eq d.val
      rw [d.2.1,finrank_fin_fun] at h
      omega,by
      apply Subspace.dualAnnihilator_le_dualAnnihilator_iff.mp
      simpa only [Subspace.dualCoannihilator_dualAnnihilator_eq] using d.2.2⟩
    left_inv := fun _ ↦ Subtype.ext Subspace.dualAnnihilator_dualCoannihilator_eq
    right_inv := fun _ ↦ Subtype.ext Subspace.dualCoannihilator_dualAnnihilator_eq }
  have dim : finrank k R.dualAnnihilator=3-finrank k R := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq R
    rw [finrank_fin_fun] at h
    omega
  rw [determinantContainingFlags,Nat.card_congr e,determinantFlags_countInSubspace,
    ←Nat.card_congr (Projectivization.equivSubmodule k R.dualAnnihilator),
    Projectivization.card_of_finrank k _ dim,Nat.card_eq_fintype_card]

end DimensionGrowth
