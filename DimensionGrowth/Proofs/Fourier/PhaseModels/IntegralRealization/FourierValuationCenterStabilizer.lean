/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Ramification.FourierFixedBranchNormalization
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierValuationBranchCenter
import all DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierValuationBranchCenter
public import TauCeti.RingTheory.Valuation.Center
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! The centre of a prolongation in the finite Galois normalization of a DVR,
and the stabilizers of its branches on an arbitrary intermediate quotient. -/
public noncomputable section
open scoped Pointwise
namespace DimensionGrowth.Fourier.NormalizationBranch
open IsDedekindDomain
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem eq_at_heightOne_center {B L : Type*} [CommRing B] [IsDedekindDomain B]
    [Field L] [Algebra B L] [IsFractionRing B L] {O : ValuationSubring L}
    (q : HeightOneSpectrum B) (h : O.IsCenteredAt q.asIdeal) :
    q.valuationSubringAtPrime L = O := by
  apply (q.valuationSubringAtPrime L).eq_of_le_of_ne_top _ <|
    h.ne_top_of_ne_bot (IsFractionRing.injective B L) q.ne_bot
  rintro x ⟨a,s,hs,rfl⟩
  rw [← O.valuation_le_one_iff, map_mul, map_inv₀,
    (h.valuation_algebraMap_eq_one_iff s).mpr hs, inv_one, mul_one]
  exact h.valuation_algebraMap_le_one a

variable (A K N : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field N] [Algebra K N]
    [FiniteDimensional K N] [IsGalois K N] [Algebra A N] [IsScalarTower A K N]
local notation "B" => integralClosure A N
local notation "G" => Gal(N/K)
local instance valuationCenterGaloisAction : MulSemiringAction G B :=
  IsIntegralClosure.MulSemiringAction A K N B
variable (O : ValuationSubring N) [Algebra A O] [IsScalarTower A O N]

/-- Contraction of the maximal ideal through the canonical inclusion of the normalization. -/
def valuationCenter : Ideal B :=
  (IsLocalRing.maximalIdeal O).comap (normalizationToValuation (A:=A) O)

instance valuationCenter_isPrime : (valuationCenter A N O).IsPrime :=
  Ideal.comap_isPrime _ _

omit [IsDomain A] [IsDiscreteValuationRing A] in
/-- The contracted maximal ideal is the actual centre in the sense of valuation theory. -/
theorem isCenteredAt_valuationCenter : O.IsCenteredAt (valuationCenter A N O) where
  algebraMap_mem b := (normalizationToValuation (A:=A) O b).property
  algebraMap_mem_nonunits_iff b := by
    rw [ValuationSubring.mem_nonunits_iff]
    exact (O.valuation_lt_one_iff (normalizationToValuation (A:=A) O b)).symm

/-- The decomposition group equals the stabilizer of the actual normalization prime. -/
theorem decomposition_eq_centerStabilizer (hn : O ≠ ⊤) :
    O.decompositionSubgroup K = MulAction.stabilizer G (valuationCenter A N O) := by
  have : IsDedekindDomain B := integralClosure.isDedekindDomain A K N
  have : IsFractionRing B N := IsIntegralClosure.isFractionRing_of_finite_extension A K N B
  let q : HeightOneSpectrum B :=
    ⟨valuationCenter A N O, inferInstance, (isLocalization_normalizationAtValuation
      (A:=A) (K:=K) O hn).1⟩
  have center : O.IsCenteredAt q.asIdeal := isCenteredAt_valuationCenter A N O
  refine le_antisymm center.stabilizer_le fun g hg ↦ ?_
  have stable : g • q.asIdeal = q.asIdeal := hg
  have other := center.smul g
  rw [stable] at other
  exact (eq_at_heightOne_center q other).symm.trans (eq_at_heightOne_center q center)

/-- Inside an arbitrary intermediate subgroup the actual centre stabilizer is obtained
by intersection with the valuation decomposition group. -/
theorem centerStabilizer_map_subgroup (hn : O ≠ ⊤) (H : Subgroup G) :
    (MulAction.stabilizer H (valuationCenter A N O)).map H.subtype =
      O.decompositionSubgroup K ⊓ H := by
  rw [decomposition_eq_centerStabilizer A K N O hn]
  exact Subgroup.subgroupOf_map_subtype (MulAction.stabilizer G (valuationCenter A N O)) H

omit [IsDomain A] [IsDiscreteValuationRing A] [FiniteDimensional K N] in
/-- A representative g of a sheet selects the centre of the inverse translate of O. -/
theorem isCenteredAt_cosetTranslate (g : G) :
    (g⁻¹ • O).IsCenteredAt (g⁻¹ • valuationCenter A N O) :=
  (isCenteredAt_valuationCenter A N O).smul g⁻¹

private theorem conjugate_center_eq_sheet {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (x : X) (D H : Subgroup Γ) (hd : D = MulAction.stabilizer Γ x) (g : Γ) :
    ((MulAction.stabilizer H (g⁻¹ • x)).map H.subtype).map (MulAut.conj g).toMonoidHom =
      (MulAction.stabilizer D (QuotientGroup.mk g : Γ ⧸ H)).map D.subtype := by
  let s : Γ ⧸ H := QuotientGroup.mk 1
  have hs : MulAction.stabilizer Γ s = H := MulAction.stabilizer_quotient H
  have eq : QuotientGroup.mk g = g • s := by
    change QuotientGroup.mk g = QuotientGroup.mk (g * 1)
    rw [mul_one]
  change ((MulAction.stabilizer Γ (g⁻¹ • x)).subgroupOf H |>.map H.subtype).map _ =
    ((MulAction.stabilizer Γ (QuotientGroup.mk g : Γ ⧸ H)).subgroupOf D).map _
  rw [Subgroup.subgroupOf_map_subtype, Subgroup.subgroupOf_map_subtype, eq,
    MulAction.stabilizer_smul_eq_stabilizer_map_conj,
    MulAction.stabilizer_smul_eq_stabilizer_map_conj, hs, ← hd]
  ext t
  simp only [Subgroup.mem_map_equiv, Subgroup.mem_inf, MulAut.conj_symm_apply,
    inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  exact and_comm

/-- Conjugating the original H-branch stabilizer by g gives exactly the stabilizer
of its sheet gH inside the chosen decomposition group, as subgroups of the ambient Galois group. -/
theorem coset_centerStabilizer_conjugate (hn : O ≠ ⊤) (H : Subgroup G) (g : G) :
    ((MulAction.stabilizer H (g⁻¹ • valuationCenter A N O)).map H.subtype).map
        (MulAut.conj g).toMonoidHom =
      (MulAction.stabilizer (O.decompositionSubgroup K) (QuotientGroup.mk g : G ⧸ H)).map
        (O.decompositionSubgroup K).subtype :=
  conjugate_center_eq_sheet _ _ _ (decomposition_eq_centerStabilizer A K N O hn) g

/-- The actual different exponent and ramification index at the branch indexed by gH
are those of its sheet stabilizer inside the decomposition group, expressed at the
inverse-translated normalization prime. This applies to arbitrary intermediate subgroups. -/
theorem original_eq_cosetDecomposition (hn : O ≠ ⊤) (H : Subgroup G) (g : G) :
    let D := O.decompositionSubgroup K
    let S := MulAction.stabilizer D (QuotientGroup.mk g : G ⧸ H)
    let c := (MulAut.conj g).symm.toMonoidHom
    let m := g⁻¹ • valuationCenter A N O
    original A K N m H =
      inDecomposition A K N m (Subgroup.map_mono (f:=c) (Subgroup.map_subtype_le S)) := by
  let D := O.decompositionSubgroup K
  let S := MulAction.stabilizer D (QuotientGroup.mk g : G ⧸ H)
  let c := (MulAut.conj g).symm.toMonoidHom
  let m := g⁻¹ • valuationCenter A N O
  have hm : m ≠ ⊥ := by
    intro h
    apply (isLocalization_normalizationAtValuation (A:=A) (K:=K) O hn).1
    exact (smul_inv_smul g (valuationCenter A N O)).symm.trans
      ((congrArg (g • ·) h).trans (Ideal.smul_bot g))
  have hd : D.map c = MulAction.stabilizer G m := by
    rw [show MulAction.stabilizer G m = _ from
      MulAction.stabilizer_smul_eq_stabilizer_map_conj g⁻¹ (valuationCenter A N O),
      ← decomposition_eq_centerStabilizer A K N O hn]
    congr 1
  have hs : (S.map D.subtype).map c = (MulAction.stabilizer H m).map H.subtype :=
    (Subgroup.map_symm_eq_iff_map_eq (e:=MulAut.conj g) ((MulAction.stabilizer H m).map H.subtype)).mpr (coset_centerStabilizer_conjugate A K N O hn H g)
  have rewrite_pair {U V Y Z : Subgroup G} (hu : U = Y) (hv : V = Z) (h : U ≤ V) (k : Y ≤ Z) :
      inDecomposition A K N m h = inDecomposition A K N m k := by cases hu; cases hv; rfl
  exact (original_eq_inDecomposition A K N m hm H).trans
    (rewrite_pair hs.symm hd.symm _ _)

end DimensionGrowth.Fourier.NormalizationBranch
