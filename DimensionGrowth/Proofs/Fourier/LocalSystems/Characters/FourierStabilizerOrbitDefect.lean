/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierPermutationConductor
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Orbit defects of a permutation module, counted sheet by sheet. -/
public noncomputable section
open scoped Classical
namespace DimensionGrowth.Fourier

variable {G : Type} [Group G] [Finite G] (X : Type) [MulAction G X] [Fintype X]

/-- Double-count the pairs consisting of a sheet and a lower-group element which
fixes that sheet. The stabilizer may be any subgroup. -/
theorem sum_sheetStabilizers_eq_orbits (K : Subgroup G) :
    ∑ x : X, Nat.card (K.subgroupOf (MulAction.stabilizer G x)) =
      Nat.card (Quotient (MulAction.orbitRel K X)) * Nat.card K := by
  let es (x : X) : K.subgroupOf (MulAction.stabilizer G x) ≃ MulAction.stabilizer K x :=
    { toFun := fun v ↦ ⟨⟨v.val.val,v.property⟩,v.val.property⟩,
      invFun := fun v ↦ ⟨⟨v.val.val,v.property⟩,v.val.property⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let ef : (Σ x : X, MulAction.stabilizer K x) ≃ (Σ g : K, MulAction.fixedBy X g) :=
    (Equiv.subtypeProdEquivSigmaSubtype (fun (x : X) (g : K) ↦ g • x = x)).symm.trans <|
      ((Equiv.prodComm X K).subtypeEquiv (fun _ ↦ Iff.rfl)).trans <|
      Equiv.subtypeProdEquivSigmaSubtype (fun (g : K) (x : X) ↦ g • x = x)
  let eqv := ((Equiv.sigmaCongrRight es).trans ef).trans (MulAction.sigmaFixedByEquivOrbitsProdGroup K X)
  simpa only [Nat.card_sigma,Nat.card_prod] using Nat.card_congr eqv

/-- The degree times the orbit defect is the sum of stabilizer defects at the
individual sheets. This identity applies before any choice of orbit representatives. -/
theorem lowerOrbitDefect_eq_sum_sheetDefects (K : Subgroup G) :
    ((Nat.card X : ℤ) - Nat.card (Quotient (MulAction.orbitRel K X))) * Nat.card K =
      ∑ x : X, ((Nat.card K : ℤ) - Nat.card (K.subgroupOf (MulAction.stabilizer G x))) := by
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Nat.cast_sum, sum_sheetStabilizers_eq_orbits, Nat.cast_mul, Nat.card_eq_fintype_card,sub_mul]

end DimensionGrowth.Fourier
