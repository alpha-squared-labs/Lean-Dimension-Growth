/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightPureEndSpectrum
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.KroneckerEigenvalueBound

/-! Absolute values on a single pair of pure blocks with possibly different
weights. This also applies when one of the two factors comes from the base. -/
public noncomputable section
open Matrix Polynomial Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [Field E] (ι : E →+* ℂ)

theorem matrixInverse_root {m : ℕ} (A : GL (Fin m) E) {z : ℂ}
    (hz : (A.val.charpoly.map ι).IsRoot z) :
    (A⁻¹.val.charpoly.map ι).IsRoot z⁻¹ := by
  apply Polynomial.isRoot_of_mem_roots
  rw [Matrix.coe_units_inv,roots_map_charpoly_inv ι A.isUnit]
  exact Multiset.mem_map.mpr ⟨z,(Polynomial.mem_roots (A.val.charpoly_monic.map ι).ne_zero).mpr hz,rfl⟩

theorem matrixInverse_root_norm {m : ℕ} (A : GL (Fin m) E) (R : ℝ)
    (h : ∀ z, (A.val.charpoly.map ι).IsRoot z → ‖z‖ = R) :
    ∀ z, (A⁻¹.val.charpoly.map ι).IsRoot z → ‖z‖ = R⁻¹ := by
  intro z hz
  have root := matrixInverse_root ι A⁻¹ hz
  rw [inv_inv] at root
  rw [← h _ root,norm_inv,inv_inv]

theorem matrixKronecker_root_norm {G : Type*} [Group G] {a b : ℕ}
    (ρ : G →* GL (Fin a) E) (σ : G →* GL (Fin b) E) (g : G) {R S : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hr : ∀ z, ((ρ g).val.charpoly.map ι).IsRoot z → ‖z‖ = R)
    (hs : ∀ z, ((σ g).val.charpoly.map ι).IsRoot z → ‖z‖ = S) {z : ℂ}
    (hz : (((kroneckerRepresentation ρ σ) g).val.charpoly.map ι).IsRoot z) : ‖z‖ = R*S := by
  apply le_antisymm
  · exact norm_le_mul_of_isRoot_charpoly_kroneckerMonoidHom ι _ _ hR.le hS.le
      (fun t ht ↦ (hr t ht).le) (fun t ht ↦ (hs t ht).le) z hz
  · have root := matrixInverse_root ι (kroneckerRepresentation ρ σ g) hz
    rw [← map_inv] at root
    have le := norm_le_mul_of_isRoot_charpoly_kroneckerMonoidHom ι (ρ g⁻¹).val (σ g⁻¹).val
      (inv_pos.mpr hR).le (inv_pos.mpr hS).le
      (fun t ht ↦ (matrixInverse_root_norm ι (ρ g) R hr t (by rwa [← map_inv])).le)
      (fun t ht ↦ (matrixInverse_root_norm ι (σ g) S hs t (by rwa [← map_inv])).le) z⁻¹ root
    rw [norm_inv,← mul_inv] at le
    have pos : 0 < ‖z‖ := by
      apply norm_pos_iff.mpr
      intro eq
      subst z
      rw [← Matrix.charpoly_map,← Matrix.mem_spectrum_iff_isRoot_charpoly] at hz
      exact spectrum.zero_notMem ℂ ((kroneckerRepresentation ρ σ g).isUnit.map ι.mapMatrix) hz
    exact (inv_le_inv₀ pos (mul_pos hR hS)).mp le

/-- The Frobenius eigenvalues on Hom(A,B) have the quotient of the two
radii, at each coefficient embedding separately. -/
theorem matrixHom_root_norm {G : Type*} [Group G] {a b : ℕ}
    (ρ : G →* GL (Fin a) E) (σ : G →* GL (Fin b) E) (g : G) {R S : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hr : ∀ z, ((ρ g).val.charpoly.map ι).IsRoot z → ‖z‖ = R)
    (hs : ∀ z, ((σ g).val.charpoly.map ι).IsRoot z → ‖z‖ = S) {z : ℂ}
    (hz : (((kroneckerRepresentation (contragredient ρ) σ) g).val.charpoly.map ι).IsRoot z) :
    ‖z‖ = S / R := by
  rw [div_eq_inv_mul]
  apply matrixKronecker_root_norm ι (contragredient ρ) σ g (inv_pos.mpr hR) hS _ hs hz
  intro t ht
  rw [contragredient_val,Matrix.charpoly_transpose] at ht
  exact matrixInverse_root_norm ι (ρ g) R hr t ht

end DimensionGrowth
