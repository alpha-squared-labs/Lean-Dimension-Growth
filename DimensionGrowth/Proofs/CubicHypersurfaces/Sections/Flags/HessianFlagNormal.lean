/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima

public noncomputable section
open Matrix Module
namespace DimensionGrowth

/-- The original Plücker height is bounded by the height of any
defining covector, with no rescaling convention on that covector. -/
theorem hyperplane_height_le_givenNormal {K : Type} [Field K] [NumberField K] {n : ℕ}
    (H : Submodule K (Vec K n)) (a : Vec K n) (na : a ≠ 0)
    (ker : LinearMap.ker (dotProductEquiv K _ a) = H) : planeHeight H ≤ Height.mulHeight a := by
  let P : Matrix (Fin 1) (Fin n) K := Matrix.of (fun _ ↦ a)
  have independent : LinearIndependent K P.row := linearIndependent_unique_iff.mpr na
  have kerP : LinearMap.ker P.mulVecLin = H := by
    rw [← ker]
    ext w
    change (fun _ : Fin 1 ↦ a ⬝ᵥ w) = 0 ↔ a ⬝ᵥ w = 0
    exact ⟨fun e ↦ congrFun e 0,fun e ↦ funext (fun _ ↦ e)⟩
  have plucker : rowMinor P = a ∘ (fun c : Fin 1 → Fin n ↦ c 0) :=
    funext fun c ↦ Matrix.det_fin_one _
  rw [← kerP,commonKernel_planeHeight P independent,plucker]
  exact Height.mulHeight_comp_le _ _

/-- A rational hyperplane has a normal whose relative projective height
dominates its original Plücker height. -/
theorem hyperplane_normal_height {K : Type} [Field K] [NumberField K] {n : ℕ}
    (H : Submodule K (Vec K n)) (dim : finrank K H + 1 = n) :
    ∃ a : Vec K n, a ≠ 0 ∧ LinearMap.ker (dotProductEquiv K _ a) = H ∧
      planeHeight H ≤ Height.mulHeight a := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨a,na,ker,_⟩ := hyperplane_exists_normal H (by omega)
    exact ⟨a,na,ker,hyperplane_height_le_givenNormal H a na ker⟩

end DimensionGrowth
