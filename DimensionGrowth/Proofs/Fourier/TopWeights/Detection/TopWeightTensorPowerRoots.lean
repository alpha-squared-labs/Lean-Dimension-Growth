/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightHomSpectrum
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.StrongMixWeakBound
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.InertiaInvariantsWeights

/-! How an individual Frobenius root and a common spectral radius behave
under tensor powers, without diagonalizability. -/
public noncomputable section
open Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E G : Type*} [Field E] [Group G] {r : ℕ} (ρ : G →* GL (Fin r) E)
  (ι : E →+* ℂ) (g : G)

/-- A power of one root occurs in the corresponding tensor power. -/
theorem matrixTensorPower_root {z : ℂ} (hz : ((ρ g).val.charpoly.map ι).IsRoot z) (n : ℕ) :
    (((tensorPowerRepresentation ρ n) g).val.charpoly.map ι).IsRoot (z^n) := by
  rw [← Matrix.charpoly_map] at hz ⊢
  obtain ⟨v,hv,ev⟩ := exists_mulVec_eq_smul_of_isRoot_charpoly ((ρ g).val.map ι) z hz
  apply isRoot_charpoly_of_mulVec_eq_smul _ _ (kroneckerPowVec_ne_zero hv n)
  change ((mapRepresentation ι (tensorPowerRepresentation ρ n) g).val) *ᵥ _ = _
  rw [← tensorPowerRepresentation_mapRepresentation,tensorPowerRepresentation_mulVec_kroneckerPowVec]
  change kroneckerPowVec (((ρ g).val.map ι) *ᵥ v) _ = _
  rw [ev,kroneckerPowVec_smul]

/-- If all roots have the same positive radius, every eigenvalue of the
n-th tensor power has its n-th power as radius. -/
theorem matrixTensorPower_root_norm {R : ℝ} (pos : 0 < R)
    (h : ∀ z, ((ρ g).val.charpoly.map ι).IsRoot z → ‖z‖ = R) (n : ℕ) :
    ∀ z, (((tensorPowerRepresentation ρ n) g).val.charpoly.map ι).IsRoot z → ‖z‖ = R^n := by
  induction n with
  | zero =>
    intro z hz
    change (((1 : Matrix (Fin (r^0)) (Fin (r^0)) E).charpoly).map ι).IsRoot z at hz
    simp [Matrix.charpoly_one,Polynomial.IsRoot] at hz
    simp [sub_eq_zero.mp hz]
  | succ n ih =>
    intro z hz
    rw [pow_succ]
    exact matrixKronecker_root_norm ι (tensorPowerRepresentation ρ n) ρ g (pow_pos pos n) pos ih h hz

end DimensionGrowth
