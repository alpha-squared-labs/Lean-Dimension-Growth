/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightResidueDescent
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightGroundRanks
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightGroundFourFrame

/-! Descent of the eight-effective-variable moving equation to the actual
finite residue field, allowing repeated and conjugate determinant roots. -/
public noncomputable section
namespace DimensionGrowth.MovingEightPair

/-- A geometric `Claim.movingEightModel` presentation of a vertex-free cubic descends to the
original finite field in characteristic greater than three. -/
theorem residueFrameDescent_proved : residueFrameDescent := by
  intro k _ _ F char geo eff moving
  let ι := algebraMap k (Alg k)
  have nonzero (i : ℕ) (lo : 0 < i) (hi : i≤3) : (i:k)≠0 := fun z ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k i).mp z))
  let : NeZero (2:k) := ⟨by simpa using nonzero 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nonzero 3 (by decide) (by decide)⟩
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  obtain ⟨P,model,Q,r,e,d,reg,members,compare⟩ := ground_pencil_geometricFrame geo.1 moving
  obtain ⟨minimum,peak⟩ := ground_tangent_ranks char P Q reg members r e d compare
  obtain ⟨frame⟩ := fourFrame_of_tangent_comparison P Q reg minimum peak r e d compare
  exact moving_of_ground_fourFrame geo.1 eff P model frame

end DimensionGrowth.MovingEightPair
