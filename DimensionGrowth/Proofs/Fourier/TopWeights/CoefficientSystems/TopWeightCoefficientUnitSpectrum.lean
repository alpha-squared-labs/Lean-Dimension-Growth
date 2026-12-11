/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightPureEndStalks
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RestrictScalarsLinearEquiv
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RestrictScalarsCharpoly

/-! Restriction of coefficients detects the union of all conjugate spectra.
For a unit-circle local spectrum the dual supplies a real companion. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Roots of a matrix after restriction of scalars occur at precisely the
extensions of the original embedding. -/
theorem restrictScalarsMatrix_root_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {d m : ℕ} (b : Module.Basis (Fin d) F E)
    (M : Matrix (Fin m) (Fin m) E) (ι : F →+* ℂ) (z : ℂ) :
    ((restrictScalarsMatrix b M).charpoly.map ι).IsRoot z ↔
      ∃ θ : E →+* ℂ, (∀ c, θ (algebraMap F E c) = ι c) ∧ (M.charpoly.map θ).IsRoot z := by
  let e := restrictScalarsEquiv b m
  have h : e.conj ((restrictScalarsMatrix b M).mulVecLin) = M.mulVecLin.restrictScalars F :=
    LinearMap.ext fun w ↦ by
      obtain ⟨v,rfl⟩ := e.surjective w
      rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
      exact restrictScalarsEquiv_mulVec b M v
  have eq := (e.charpoly_conj _).symm.trans (congrArg LinearMap.charpoly h)
  rw [Matrix.charpoly_mulVecLin] at eq
  simp only [eq,isRoot_charpoly_restrictScalars_map_iff,Matrix.charpoly_mulVecLin]

/-- The contragredient is a real companion for a continuous representation
with unit-circle roots at every closed point. -/
theorem unitSpectrum_realizable {k : Type} [Field k] [Finite k] {X : Scheme.{0}} [ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : GeometricPoint X)
    {ℓ : ℕ} [Fact ℓ.Prime] {r : ℕ} (ρ : EtaleFundamentalGroup X x →* GL (Fin r) ℚ_[ℓ])
    (cont : Continuous ρ) (ι : ℚ_[ℓ] →+* ℂ)
    (radius : ∀ y z, ((ρ (geometricFrobeniusFamily f x y)).val.charpoly.map ι).IsRoot z → ‖z‖ = 1) :
    IsIotaRealizable f x ι ρ := by
  refine ⟨r,contragredient ρ,continuous_contragredient cont,fun y ↦ ?_⟩
  let g := geometricFrobeniusFamily f x y
  let A := (ρ g).val
  let D := (contragredient ρ g).val
  change ∀ j, ι ((A.charpoly * D.charpoly).coeff j) ∈ Set.range ((↑) : ℝ → ℂ)
  rw [← Matrix.charpoly_mulVecLin,← Matrix.charpoly_mulVecLin,coeff_charpoly_mul_mem_range_ofReal_iff]
  intro m _
  rw [← Matrix.mulVecLin_pow,← Matrix.mulVecLin_pow,Matrix.trace_mulVecLin_eq,
    Matrix.trace_mulVecLin_eq,map_add]
  have dual := map_trace_inv_transpose_pow_of_norm_sq ι (ρ g).isUnit (Q := 1)
    (fun a ha ↦ by rw [radius y a ha,one_pow]) m
  simp only [Complex.ofReal_one,one_pow,inv_one,one_mul] at dual
  have hD : D = (A⁻¹)ᵀ := by rw [show D = ((ρ g)⁻¹.val)ᵀ from contragredient_val ρ g, Matrix.coe_units_inv]
  rw [hD,dual]
  let a := ι ((A ^ m).trace)
  change a + (starRingEnd ℂ) a ∈ _
  exact ⟨2 * a.re, by rw [Complex.add_conj]⟩

end DimensionGrowth
