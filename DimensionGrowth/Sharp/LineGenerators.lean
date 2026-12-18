/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.SweptPolar
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import Mathlib.Tactic

/-! Two independent projective generators. No summation over scalar
multiples or choices of integral representatives is needed here. -/
@[expose] public noncomputable section
open Module
namespace DimensionGrowth.SharpQuartic

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def through (x y : Point K n) := Submodule.span K ({x.rep,y.rep} : Set (Vec K n))

theorem generators (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ E ≥ (2:ℝ), ∀ D ≥ (1:ℝ), ∀ U : Submodule K (Vec K n),
      finrank K U = 2 → planeHeight U ≤ D →
      ∃ x y : Point K n, x ∈ linearPoints U ∧ y ∈ linearPoints U ∧ through x y = U ∧
        x.mulHeight ≤ E*Real.sqrt D ∧ y.mulHeight ≤ (E*Real.sqrt D)^2/x.mulHeight := by
  obtain ⟨a,ha,mins⟩ := latticeMinima K n
  let E := 2*a
  have he : 2 ≤ E := by unfold E; linarith
  refine ⟨E,he,?_⟩
  intro D hd U dim height
  let L (i : Fin 2) := 2*relMinimum U (i.val+1)
  obtain ⟨v,li,span,box⟩ := frame_of_minimumWidths U dim L (fun _ ↦ le_rfl)
  let p (i : Fin 2) := Projectivization.mk K (v i) (li.ne_zero i)
  have pts (i : Fin 2) : p i ∈ linearPoints U ∧ (p i).mulHeight ≤ L i ∧
      ∀ W : Submodule K (Vec K n), (p i).rep ∈ W → v i ∈ W := by
    have mem : v i ∈ U := span ▸ Submodule.subset_span (Set.mem_range_self i)
    obtain ⟨u,eq⟩ := Projectivization.exists_smul_eq_mk_rep K (v i) (li.ne_zero i)
    change (u:K) • v i = (p i).rep at eq
    refine ⟨show (p i).rep ∈ U from eq ▸ U.smul_mem _ mem,?_,?_⟩
    · rw [Projectivization.mulHeight_mk]
      have unit : 1 ≤ L i := by
        have h := relMinimum_one_le U (show 1 ≤ i.val+1 by omega) (by omega)
        unfold L
        linarith
      exact height_of_integralWidth (v i) unit (fun j ↦ ⟨(box i).1 j,(box i).2 j⟩)
    · intro W h
      rw [←eq] at h
      exact (W.smul_mem_iff u.ne_zero).mp h
  have hit (i) := (pts i).1
  have join : through (p 0) (p 1) = U := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (Set.insert_subset (hit 0) (Set.singleton_subset_iff.mpr (hit 1)))
    · rw [←span]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply (pts i).2.2
      exact Submodule.subset_span (by fin_cases i <;> simp)
  have prod := (mins U).2.1.trans (mul_le_mul_of_nonneg_left height (by linarith : 0 ≤ a))
  rw [dim,Fin.prod_univ_two] at prod
  have cost : L 0 * L 1 ≤ (E*Real.sqrt D)^2 := by
    rw [mul_pow,Real.sq_sqrt (by linarith)]
    have aux : 4*a ≤ E^2 := by unfold E; nlinarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right aux (by linarith : 0 ≤ D))
    change 2*relMinimum U 1*(2*relMinimum U 2) ≤ _
    change relMinimum U 1*relMinimum U 2 ≤ _ at prod
    linarith
  have h0 := (pts 0).2.1
  have h1 := (pts 1).2.1
  have pos := (p 0).mulHeight_pos
  have ordered : L 0 ≤ L 1 :=
    mul_le_mul_of_nonneg_left (relMinimum_mono U (by simp) (by simp [dim])) (by norm_num)
  refine ⟨p 0,p 1,hit 0,hit 1,join,h0.trans ?_,(le_div_iff₀ pos).mpr ?_⟩
  · apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [sq]
    exact (mul_le_mul_of_nonneg_left ordered (pos.le.trans h0)).trans cost
  · rw [mul_comm]
    exact (mul_le_mul h0 h1 (p 1).mulHeight_pos.le (pos.le.trans h0)).trans cost

end DimensionGrowth.SharpQuartic
