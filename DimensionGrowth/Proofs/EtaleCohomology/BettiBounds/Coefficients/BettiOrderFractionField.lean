/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiCharacterCoefficientField
public import Mathlib.RingTheory.Localization.FractionRing

/-! The finite two-adic character field is the fraction field of the
coefficient order that appears before passage to rational cohomology. -/
@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => characterOrder ι ψ
local notation "K" => characterCoefficientField ι ψ
local notation "C" => Subfield.closure ((O) : Set Coeff)

private theorem rational_mem_orderClosure (q : ℚ_[2]) : algebraMap ℚ_[2] Coeff q ∈ (C) := by
  obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective ℤ_[2] q
  rw [← h,map_div₀,← IsScalarTower.algebraMap_apply ℤ_[2] ℚ_[2] Coeff,
    ← IsScalarTower.algebraMap_apply ℤ_[2] ℚ_[2] Coeff]
  exact (C).div_mem (Subfield.subset_closure ((O).algebraMap_mem a))
    (Subfield.subset_closure ((O).algebraMap_mem b))

theorem characterField_mem_orderClosure (x : (K)) : (x : Coeff) ∈ (C) := by
  refine IntermediateField.adjoin_induction (F := ℚ_[2]) (motive := fun x _ ↦ x ∈ (C)) ?_ ?_ ?_ ?_ ?_ x.property
  · intro z hz
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
    apply Subfield.subset_closure
    exact ⟨universal k ℤ_[2] a, specialize_universal k ι ψ a⟩
  · exact rational_mem_orderClosure ι ψ
  · exact fun _ _ _ _ ↦ (C).add_mem
  · exact fun _ _ ↦ (C).inv_mem
  · exact fun _ _ _ _ ↦ (C).mul_mem

instance characterOrderFieldAlgebra : Algebra (O) (K) := (orderToCharacterField ι ψ).toAlgebra

theorem characterOrder_isFractionRing : IsFractionRing (O) (K) := by
  have inj : Function.Injective (algebraMap (O) (K)) := fun _ _ e ↦ Subtype.ext (congrArg (fun z : ↥(K) ↦ (z : Coeff)) e)
  have : FaithfulSMul (O) (K) := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  apply IsFractionRing.of_field
  intro x
  obtain ⟨a,ha,b,hb,h⟩ := Subfield.mem_closure_iff.mp (characterField_mem_orderClosure ι ψ x)
  have incl : Subring.closure ((O) : Set Coeff) ≤ (O).toSubring := Subring.closure_le.mpr fun _ h ↦ h
  exact ⟨⟨a,incl ha⟩,⟨b,incl hb⟩,Subtype.ext h.symm⟩

end DimensionGrowth.BettiPhaseGraph
