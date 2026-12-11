/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveCoefficientTopNorm
public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurvePureBlockSystems

/-! Multiplying a continuous finite-coefficient representation by a scalar
character, including its embedded compact-trace input and local power traces. -/
public noncomputable section
open Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {G E : Type*} [Group G] [Field E] {r : ℕ}
    (χ : G →* Eˣ) (ρ : G →* GL (Fin r) E)

/-- Tensor a matrix representation by the inverse of a scalar character. -/
@[expose] def inverseCharacterTwist : G →* GL (Fin r) E where
  toFun g := GeneralLinearGroup.scalar (Fin r) (χ g)⁻¹ * ρ g
  map_one' := by simp
  map_mul' a b := by
    simp only [map_mul,_root_.mul_inv_rev]
    let A := GeneralLinearGroup.scalar (Fin r) (χ a)⁻¹
    let B := GeneralLinearGroup.scalar (Fin r) (χ b)⁻¹
    change B * A * (ρ a * ρ b) = (A * ρ a) * (B * ρ b)
    rw [GeneralLinearGroup.scalar_commute (χ b)⁻¹ A]
    simp only [mul_assoc]
    rw [←mul_assoc B (ρ a) (ρ b), GeneralLinearGroup.scalar_commute (χ b)⁻¹ (ρ a), mul_assoc]

/-- The underlying matrix is scaled by the inverse of the original scalar. -/
theorem inverseCharacterTwist_val (g : G) :
    ((inverseCharacterTwist χ ρ) g).val = ((χ g : E)⁻¹) • (ρ g).val := by
  simp only [inverseCharacterTwist,MonoidHom.coe_mk,OneHom.coe_mk,Units.val_mul,
    GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,←Matrix.smul_eq_diagonal_mul]
  rw [Units.val_inv_eq_inv_val]

/-- Continuity is preserved after restriction to rational coefficients. -/
theorem continuous_inverseCharacterTwist [TopologicalSpace G] [IsTopologicalGroup G]
    [Algebra ℚ_[2] E] {l : ℕ} (b : Module.Basis (Fin l) ℚ_[2] E)
    (hχ : letI := leftMulMatrixTopology b; Continuous χ) (hρ : Continuous (restrictScalarsRep b ρ)) :
    Continuous (restrictScalarsRep b (inverseCharacterTwist χ ρ)) := by
  let : TopologicalSpace E := leftMulMatrixTopology b
  have : IsTopologicalRing E := isTopologicalRing_leftMulMatrixTopology b
  have cρ := (continuous_iff_continuous_restrictScalarsRep b ρ).mpr hρ
  apply (continuous_iff_continuous_restrictScalarsRep b _).mp
  have cval : Continuous (fun g ↦ ((inverseCharacterTwist χ ρ) g).val) := by
    simp_rw [inverseCharacterTwist_val]
    apply continuous_matrix
    intro i j
    change Continuous fun g ↦ ((χ g : E)⁻¹) * (ρ g).val i j
    have h : Continuous (fun g ↦ ((χ g : E)⁻¹)) := by
      simpa only [Function.comp_def,Units.val_inv_eq_inv_val] using Units.continuous_coe_inv.comp hχ
    exact h.mul ((Units.continuous_val.comp cρ).matrix_elem i j)
  exact Units.continuous_iff.mpr ⟨cval,by simpa only [Function.comp_def,map_inv] using cval.comp continuous_inv⟩

/-- A coefficient scalar of the same embedded radius makes every local
Frobenius eigenvalue have absolute value one. -/
theorem inverseCharacterTwist_unitRoots (θ : E →+* ℂ) (g : G)
    (pure : ∀ z, ((ρ g).val.charpoly.map θ).IsRoot z → ‖z‖ = ‖θ (χ g)‖)
    {z : ℂ} (hz : ((((inverseCharacterTwist χ ρ) g).val.charpoly).map θ).IsRoot z) : ‖z‖ = 1 := by
  let A := (ρ g).val
  have eq : (((inverseCharacterTwist χ ρ) g).val).mulVecLin = ((χ g : E)⁻¹) • A.mulVecLin := by
    rw [inverseCharacterTwist_val]
    apply LinearMap.ext
    intro v
    change ((χ g : E)⁻¹ • (ρ g).val) *ᵥ v = (χ g : E)⁻¹ • ((ρ g).val *ᵥ v)
    rw [Matrix.smul_mulVec]
  rw [←Matrix.charpoly_mulVecLin,eq] at hz
  have root := isRoot_charpoly_div_of_isRoot_charpoly_smul θ A.mulVecLin (inv_ne_zero (χ g).ne_zero) hz
  rw [Matrix.charpoly_mulVecLin] at root
  have radius := pure _ root
  change ‖z / θ ((χ g : E)⁻¹)‖ = ‖θ (χ g)‖ at radius
  rw [map_inv₀,div_inv_eq_mul,norm_mul] at radius
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr ((map_ne_zero θ).mpr (χ g).ne_zero)) (radius.trans (one_mul _).symm)

/-- The original power trace is recovered by the same power of the scalar. -/
theorem inverseCharacterTwist_tracePower (g : G) (N : ℕ) :
    ((ρ g).val ^ N).trace = (χ g : E)^N * ((((inverseCharacterTwist χ ρ) g).val)^N).trace := by
  rw [inverseCharacterTwist_val,smul_pow,Matrix.trace_smul,smul_eq_mul,inv_pow,
    ←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (χ g).ne_zero),one_mul]

end DimensionGrowth
