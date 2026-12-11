/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierSwanReduction
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierSwanReduction
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! A character summand of an integral deck lattice retains its dimension on
reduction, including at characteristic two when the deck group has odd order. -/
public noncomputable section
open Module TensorProduct
open scoped TensorProduct
namespace DimensionGrowth.Fourier
variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]

private def inverseDeckCharacterTwist (ρ : Representation R G V) (χ : G →* Rˣ) : Representation R G V where
  toFun g := (((χ g)⁻¹).val : R) • ρ g
  map_one' := by simp
  map_mul' g h := by
    ext v
    simp [smul_smul,mul_comm]

variable (ρ : Representation R G V) (χ : G →* Rˣ) (g : G)
    (gen : ∀ h : G, ∃ n : ℕ, g ^ n = h)

include gen in
private theorem deckTwist_fixed_generator (S : Type*) [Field S] [Algebra R S] :
    (extendLattice S (inverseDeckCharacterTwist ρ χ)).invariants =
      Module.End.eigenspace (extendLattice S ρ g) (algebraMap R S (χ g).val) := by
  let τ := extendLattice S (inverseDeckCharacterTwist ρ χ)
  have twist : τ g = algebraMap R S ((χ g)⁻¹).val • extendLattice S ρ g := by
    change (((χ g)⁻¹).val • ρ g).baseChange S = algebraMap R S ((χ g)⁻¹).val • (ρ g).baseChange S
    rw [LinearMap.baseChange_smul,algebraMap_smul]
  ext x
  have gv : x ∈ τ.invariants ↔ τ g x = x := by
    refine ⟨fun hx ↦ hx g,fun hx h ↦ ?_⟩
    obtain ⟨n,rfl⟩ := gen h
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,map_mul,mul_apply_eq_comp,hx,ih]
  rw [gv,Module.End.mem_eigenspace_iff,twist,LinearMap.smul_apply]
  constructor
  · intro eq
    have h := congrArg (fun z ↦ (algebraMap R S (χ g).val) • z) eq
    simpa only [← mul_smul,←map_mul,Units.val_mul,Units.mul_inv,Units.val_one,map_one,one_smul] using h
  · intro eq
    rw [eq,smul_smul,←map_mul]
    simp

include gen in
/-- For a finite cyclic group of invertible order acting on a finite free
local lattice, every integral character has the same eigenspace dimension
in any two coefficient fields of this lattice. -/
theorem deckEigenspaceRank_specialization [IsLocalRing R] [Fintype G] [Invertible (Fintype.card G : R)]
    [Module.Free R V] [Module.Finite R V] (K k : Type*) [Field K] [Field k] [Algebra R K] [Algebra R k] :
    finrank K (Module.End.eigenspace (extendLattice K ρ g) (algebraMap R K (χ g).val)) =
      finrank k (Module.End.eigenspace (extendLattice k ρ g) (algebraMap R k (χ g).val)) := by
  let τ := inverseDeckCharacterTwist ρ χ
  have := free_invariants τ
  rw [←deckTwist_fixed_generator ρ χ g gen K,←deckTwist_fixed_generator ρ χ g gen k,
    ←(invariantsOfUnitOrder K τ).finrank_eq,←(invariantsOfUnitOrder k τ).finrank_eq,
    Module.finrank_baseChange,Module.finrank_baseChange]

end DimensionGrowth.Fourier
