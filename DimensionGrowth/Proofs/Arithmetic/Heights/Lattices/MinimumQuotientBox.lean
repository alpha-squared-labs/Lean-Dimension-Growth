/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexBoxes

/-! Integral minimum rows for a given surjective quotient. Their entire
rectangular volume is measured by the original height of its kernel. -/

public noncomputable section
open Module Matrix
namespace DimensionGrowth

theorem minimumQuotientBox (K : Type) [Field K] [NumberField K]
    (n m : ℕ) : ∃ C ≥ (1:ℝ), ∀ Q : Vec K n →ₗ[K] Vec K m, Function.Surjective Q →
    ∃ (T : Vec K m ≃ₗ[K] Vec K m) (R : Vec ℝ m), (∀ i, 1 ≤ R i) ∧
      (∀ B ≥ (1:ℝ), (T.toLinearMap.comp Q) '' integralBox K n B ⊆ rectBox (fun i ↦ B*R i)) ∧
      (∏ i, R i) ≤ C*planeHeight (LinearMap.ker Q) := by
  obtain ⟨C,hC,frames⟩ := shortVertexImageWidths K n m
  refine ⟨C,hC,?_⟩
  intro Q onto
  let V := LinearMap.ker Q
  have dim := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have rank : finrank K (coordinateAnnihilator V) = m := by
    have h := coordinateAnnihilator_rank V
    change m + finrank K V = n at dim
    omega
  obtain ⟨P,R,sur,ker,unit,prod,maps⟩ := frames V rank
  let T := (Q.quotKerEquivOfSurjective onto).symm.trans
    ((Submodule.quotEquivOfEq (LinearMap.ker Q) (LinearMap.ker P) ker.symm).trans
      (P.quotKerEquivOfSurjective sur))
  have comm (x) : T (Q x) = P x := by simp [T,Submodule.quotEquivOfEq_mk]
  refine ⟨T,R,unit,?_,prod⟩
  rintro B hB _ ⟨x,hx,rfl⟩ i
  change integralWidth (T (Q x) i) (B*R i)
  rw [comm,mul_comm]
  exact maps B hB hx i

end DimensionGrowth
