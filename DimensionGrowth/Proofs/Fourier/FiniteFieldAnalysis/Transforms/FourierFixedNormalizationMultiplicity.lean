/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizationStalkDifferent
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierValuationCenterStabilizer
import all DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierValuationCenterStabilizer
import all DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierValuationBranchCenter
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Ramification.FourierFixedBranchNormalization
import all StacksFrontier.RingTheory.DiscreteValuationRing.Inertia.DecompositionTower

/-! Realizing the local different of an orbit on the very fixed normalization
used in the decomposition-group calculation. -/

public noncomputable section
open IsLocalRing
open scoped Pointwise IntermediateField
namespace DimensionGrowth.Fourier.NormalizationBranch
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (A K N : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [IsAlgClosed (ResidueField A)]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field N] [Algebra K N]
    [FiniteDimensional K N] [IsGalois K N] [Algebra A N] [IsScalarTower A K N]
local notation "AutΓ" => (N ≃ₐ[K] N)
local notation "B" => integralClosure A N
local instance : MulSemiringAction AutΓ (B) := IsIntegralClosure.MulSemiringAction A K N (B)
local instance : SMulCommClass AutΓ A (B) := IsDiscreteValuationRing.smulCommClass_integralClosure A K N (B)
variable (O : ValuationSubring N) [Algebra A O] [IsScalarTower A O N]
variable (H : Subgroup (N ≃ₐ[K] N))
local notation "M" => IntermediateField.fixedField (F := K) (E := N) H
local notation "C" => FixedPoints.subalgebra A (B) H
/-- The localized Kähler different on an actual restriction of a valuation equals the
arithmetic coefficient attached to the same common normalization centre. -/
theorem restrictedFixedValuation_kaehlerLength (V : ValuationSubring (M))
    [algV : Algebra A V] [towerV : IsScalarTower A V (M)]
    [Module.Finite V (KaehlerDifferential A V)] (hw : V ≠ ⊤)
    (eq : V = O.comap (algebraMap (M) N)) :
    (Module.length (V) (V ⧸ _root_.fittingIdeal (R:=V) («M»:=KaehlerDifferential A (V)) 0)).toNat =
      (original A K N (valuationCenter A N O) H).1 := by
  obtain ⟨j,hj,hint⟩ := IsDiscreteValuationRing.exists_isIntegralClosure_fixedPoints A K N (↥(B)) H
  let := j.toAlgebra
  have : IsIntegralClosure (C) A (M) := hint
  have : IsScalarTower A (C) (M) := .of_algebraMap_eq fun r ↦ (j.commutes r).symm
  have : IsDedekindDomain (C) := (subgroup_normal A K N H).1
  have : Module.Finite A (C) := (subgroup_normal A K N H).2
  have : IsFractionRing (C) (M) := IsIntegralClosure.isFractionRing_of_finite_extension A K (M) (C)
  have : Module.IsTorsionFree A N := .trans_faithfulSMul A K N
  have : Module.IsTorsionFree A (B) := Module.IsTorsionFree.of_faithfulSMul (B) A N
  have : Module.IsTorsionFree A (C) := Module.IsTorsionFree.of_faithfulSMul (C) A (B)
  let c := j.toRingHom.codRestrict V.toSubring fun b ↦ by
    rw [eq]
    change (j b : N) ∈ O
    rw [hj]
    exact (normalizationToValuation (A:=A) O (b : B)).property
  let := c.toAlgebra
  have : IsScalarTower (C) V (M) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A (C) V := .of_algebraMap_eq fun r ↦
    Subtype.ext ((IsScalarTower.algebraMap_apply A V (M) r).symm.trans (j.commutes r).symm)
  let q := (maximalIdeal V).under (C)
  obtain ⟨hn,loc⟩ := isLocalization_at_valuationCenter («B» := (C)) V hw
  have : q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hn
  have coeff := localNormalization_kaehlerLength A K (M) (C) V q hn
  have center : q = (valuationCenter A N O).under (C) := by
    ext r
    change c r ∈ maximalIdeal V ↔ normalizationToValuation (A:=A) O (r:B) ∈ maximalIdeal O
    rw [←ValuationSubring.coe_mem_nonunits_iff,←ValuationSubring.coe_mem_nonunits_iff]
    change (j r) ∈ V.nonunits ↔ _
    rw [eq, ValuationSubring.mem_nonunits_comap]
    change (j r : N) ∈ O.nonunits ↔ algebraMap (B) N (r:B) ∈ O.nonunits
    rw [hj]
  rw [center] at coeff
  exact coeff

end DimensionGrowth.Fourier.NormalizationBranch
