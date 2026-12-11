/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightLisseExactCompanions
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RealizableBlockPurity

/-! A continuous subquotient of a realizable arithmetic representation
is realizable, even when the maps do not split equivariantly. This applies
to images of projectors and to the subquotients in arithmetic Leray rows. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}} [ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : GeometricPoint X)
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ)
local notation "Γ" => EtaleFundamentalGroup X x
local notation "K" => ℚ_[ℓ]
local notation "Fr" y:arg => geometricFrobeniusFamily f x (y)

private theorem realTrace_iff {a b : ℕ} (A : Matrix (Fin a) (Fin a) (K)) (D : Matrix (Fin b) (Fin b) (K)) :
    (∀ j, ι ((A.charpoly * D.charpoly).coeff j) ∈ Set.range ((↑) : ℝ → ℂ)) ↔
      ∀ m, 1 ≤ m → ι ((A ^ m).trace + (D ^ m).trace) ∈ Set.range ((↑) : ℝ → ℂ) := by
  simpa only [Matrix.charpoly_mulVecLin,←Matrix.mulVecLin_pow,Matrix.trace_mulVecLin_eq] using
    coeff_charpoly_mul_mem_range_ofReal_iff ι A.mulVecLin D.mulVecLin

private theorem sumRep_tracePower {a b : ℕ} (ρ : Γ →* GL (Fin a) (K)) (κ : Γ →* GL (Fin b) (K)) (g : Γ) (m : ℕ) :
    ((sumRep ρ κ g).val ^ m).trace = ((ρ g).val ^ m).trace + ((κ g).val ^ m).trace := by
  rw [←Units.val_pow_eq_pow_val,←map_pow,sumRep_val,sumSplitting_blockDiag_eq_reindex]
  simp only [Matrix.trace,Fin.sum_univ_add,Matrix.diag,Matrix.reindex_apply,Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₂,
    map_pow,Units.val_pow_eq_pow_val]

private theorem realizable_of_trace_decomposition {a b c : ℕ} (ρ : Γ →* GL (Fin a) (K))
    (σ : Γ →* GL (Fin b) (K)) (κ : Γ →* GL (Fin c) (K)) (ck : Continuous κ)
    (decomp : ∀ (g : Γ) (m : ℕ), ((ρ g).val^m).trace = ((σ g).val^m).trace + ((κ g).val^m).trace)
    (real : IsIotaRealizable f x ι ρ) : IsIotaRealizable f x ι σ := by
  obtain ⟨d,τ,ct,pol⟩ := real
  refine ⟨c+d,sumRep κ τ,continuous_sumRep ck ct,fun y ↦ (realTrace_iff ι _ _).mpr (fun m hm ↦ ?_)⟩
  rw [sumRep_tracePower,←add_assoc,←decomp]
  exact (realTrace_iff ι _ _).mp (pol y) m hm

/-- Realizability descends through a surjective arithmetic intertwiner. -/
theorem arithmeticRealizable_of_quotient {a b : ℕ} (ρ : Γ →* GL (Fin a) (K)) (cρ : Continuous ρ)
    (σ : Γ →* GL (Fin b) (K)) (T : Matrix (Fin b) (Fin a) (K))
    (equivariance : ∀ g, T * (ρ g).val = (σ g).val * T) (onto : Function.Surjective T.mulVec)
    (source : IsIotaRealizable f x ι ρ) : IsIotaRealizable f x ι σ := by
  obtain ⟨c,κ,ct,trace⟩ := Stacks.LinearAlgebra.exists_kernelRepresentation_trace_pow_eq_add ρ σ cρ T equivariance onto
  exact realizable_of_trace_decomposition f x ι ρ σ κ ct trace source

/-- Realizability restricts through an injective arithmetic intertwiner.
The dual of the kernel on dual spaces supplies the global cokernel action. -/
theorem arithmeticRealizable_of_subrepresentation {a b : ℕ} (ρ : Γ →* GL (Fin a) (K)) (cρ : Continuous ρ)
    (σ : Γ →* GL (Fin b) (K)) (T : Matrix (Fin a) (Fin b) (K))
    (equivariance : ∀ g, T * (σ g).val = (ρ g).val * T) (inj : Function.Injective T.mulVec)
    (source : IsIotaRealizable f x ι ρ) : IsIotaRealizable f x ι σ := by
  obtain ⟨L,left⟩ := T.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have lin : (LinearMap.toMatrix' L) * T = 1 := by
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul,LinearMap.mulVecLin_toMatrix',Matrix.mulVecLin_one,left]
  have onto : Function.Surjective Tᵀ.mulVec := by
    intro z
    exact ⟨(LinearMap.toMatrix' L)ᵀ *ᵥ z,by
      rw [Matrix.mulVec_mulVec,←Matrix.transpose_mul,lin,Matrix.transpose_one,Matrix.one_mulVec]⟩
  have eqv (g : Γ) : Tᵀ * (contragredient ρ g).val = (contragredient σ g).val * Tᵀ := by
    simpa only [contragredient_val,←map_inv,←Matrix.transpose_mul] using
      congrArg Matrix.transpose (equivariance g⁻¹).symm
  obtain ⟨c,κ,ct,h⟩ := Stacks.LinearAlgebra.exists_kernelRepresentation_trace_pow_eq_add
    (contragredient ρ) (contragredient σ) (continuous_contragredient cρ) Tᵀ eqv onto
  apply realizable_of_trace_decomposition f x ι ρ σ (contragredient κ) (continuous_contragredient ct) _ source
  intro g m
  have split := h g⁻¹ m
  rw [contragredient_val,contragredient_val,map_inv,map_inv,inv_inv,inv_inv,
    ←Matrix.transpose_pow,←Matrix.transpose_pow,Matrix.trace_transpose,Matrix.trace_transpose] at split
  rwa [contragredient_val,←Matrix.transpose_pow,Matrix.trace_transpose,←map_inv]

/-- An arithmetic subquotient needs only the injective and surjective
intertwiners of its presentation on the original base. -/
theorem arithmeticRealizable_of_subquotient {a b c : ℕ} (ρ : Γ →* GL (Fin a) (K)) (cρ : Continuous ρ)
    (σ : Γ →* GL (Fin b) (K)) (cσ : Continuous σ) (τ : Γ →* GL (Fin c) (K))
    (T : Matrix (Fin a) (Fin b) (K)) (U : Matrix (Fin c) (Fin b) (K))
    (sub : ∀ g, T * (σ g).val = (ρ g).val * T) (inj : Function.Injective T.mulVec)
    (quot : ∀ g, U * (σ g).val = (τ g).val * U) (onto : Function.Surjective U.mulVec)
    (source : IsIotaRealizable f x ι ρ) : IsIotaRealizable f x ι τ :=
  arithmeticRealizable_of_quotient f x ι σ cσ τ U quot onto
    (arithmeticRealizable_of_subrepresentation f x ι ρ cρ σ T sub inj source)

end DimensionGrowth
