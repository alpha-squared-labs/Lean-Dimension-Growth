/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Ramification.FourierFixedValuationDifferent
public import TauCeti.RingTheory.DedekindDomain.Different.Basic
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierOrbitDifferentDegree
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierOrbitDifferentDegree
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.Surjective
import all DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierValuationCenterStabilizer
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Ramification.FourierFixedBranchNormalization
import all StacksFrontier.RingTheory.DiscreteValuationRing.Inertia.DecompositionTower

/-! Transport of the original branch coefficient along an ambient Galois automorphism. -/
public noncomputable section
open scoped Pointwise nonZeroDivisors
namespace DimensionGrowth.Fourier.NormalizationBranch
open IsFractionRing IsScalarTower IsLocalRing
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

private theorem differentCoeff_equiv {A S T : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing S] [IsDedekindDomain S] [CommRing T] [IsDedekindDomain T]
    [Algebra A S] [Algebra A T] [Module.Finite A S] [Module.Finite A T]
    [Module.IsTorsionFree A S] [Module.IsTorsionFree A T]
    [Algebra.IsSeparable (FractionRing A) (FractionRing S)]
    [Algebra.IsSeparable (FractionRing A) (FractionRing T)] (e : S ≃ₐ[A] T) (m : Ideal S) :
    multiplicity m (differentIdeal A S) =
      multiplicity (m.map e.toRingHom) (differentIdeal A T) := by
  let K := FractionRing A
  let L := FractionRing S
  let L' := FractionRing T
  have : IsIntegralClosure S A L := IsIntegralClosure.of_isIntegrallyClosed _ _ _
  have : IsIntegralClosure T A L' := IsIntegralClosure.of_isIntegrallyClosed _ _ _
  have : Algebra.IsAlgebraic K L := isAlgebraic_of_isFractionRing A S ..
  have : Algebra.IsAlgebraic K L' := isAlgebraic_of_isFractionRing A T ..
  have : IsLocalization (Algebra.algebraMapSubmonoid S A⁰) L := IsIntegralClosure.isLocalization A K L S
  have : IsLocalization (Algebra.algebraMapSubmonoid T A⁰) L' := IsIntegralClosure.isLocalization A K L' T
  have : FiniteDimensional K L := .of_isLocalization A S A⁰
  have : FiniteDimensional K L' := .of_isLocalization A T A⁰
  let f : L ≃ₐ[K] L' := IsFractionRing.fieldEquivOfAlgEquiv K L L' e
  have he := (RingEquiv.refl A).map_differentIdeal_of_equiv (RingEquiv.refl K) e.toRingEquiv
    f.toRingEquiv (fun _ ↦ rfl) (fun b ↦ IsFractionRing.ringEquivOfRingEquiv_algebraMap e.toRingEquiv b)
    (RingHom.ext fun z ↦ (f.commutes z).symm)
  let E : Ideal S ≃* Ideal T :=
    { toFun := Ideal.map e.toRingHom, invFun := Ideal.map e.symm.toRingHom
      left_inv := fun _ ↦ Ideal.map_of_equiv e.toRingEquiv
      right_inv := fun _ ↦ Ideal.map_of_equiv e.toRingEquiv.symm
      map_mul' := Ideal.map_mul e.toRingHom }
  rw [← he]
  exact (multiplicity_map_eq E).symm

private def conjugateFixedEquiv {A B Γ : Type*} [CommRing A] [CommRing B] [Group Γ]
    [Algebra A B] [MulSemiringAction Γ B] [SMulCommClass Γ A B] (g : Γ) (H : Subgroup Γ) :
    FixedPoints.subalgebra A B H ≃ₐ[A] FixedPoints.subalgebra A B (H.map (MulAut.conj g).toMonoidHom) := by
  let X := FixedPoints.subalgebra A B H
  let Y := FixedPoints.subalgebra A B (H.map (MulAut.conj g).toMonoidHom)
  let e := MulSemiringAction.toAlgEquiv A B g
  have mem (b : B) : b ∈ X ↔ g • b ∈ Y := by
    constructor
    · rintro hb ⟨_,t,ht,rfl⟩
      change (g*t*g⁻¹) • (g • b) = _
      rw [mul_smul, inv_smul_smul, mul_smul, show t • b = b from hb ⟨t,ht⟩]
    · intro hb ⟨t,ht⟩
      have h := hb ⟨_,⟨t,ht,rfl⟩⟩
      change (g*t*g⁻¹) • (g • b) = g • b at h
      rw [mul_smul,inv_smul_smul,mul_smul] at h
      exact MulAction.injective g h
  have eq : X.map e.toAlgHom = Y := by
    ext b
    exact ⟨fun ⟨a,ha,hb⟩ ↦ hb ▸ (mem a).mp ha, fun hb ↦
      ⟨g⁻¹ • b,(mem _).mpr (by simpa only [smul_inv_smul] using hb),
        smul_inv_smul g b⟩⟩
  exact (X.equivMapOfInjective e.toAlgHom e.injective).trans (Subalgebra.equivOfEq _ _ eq)

private theorem originalCoeff_equiv {A S T B Γ : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing S] [IsDedekindDomain S] [CommRing T] [IsDedekindDomain T] [CommRing B] [IsDomain B]
    [Algebra A S] [Algebra A T] [Algebra A B] [Algebra S B] [Algebra T B]
    [IsScalarTower A S B] [IsScalarTower A T B] [Module.Finite A S] [Module.Finite A T]
    [Module.IsTorsionFree A S] [Module.IsTorsionFree A T] [Module.IsTorsionFree A B]
    [Module.IsTorsionFree S B] [Module.IsTorsionFree T B] [Group Γ] [Finite Γ]
    [MulSemiringAction Γ B] [IsGaloisGroup Γ A B] (e : S ≃ₐ[A] T) (m : Ideal S) :
    multiplicity m (differentIdeal A S) =
      multiplicity (m.map e.toRingHom) (differentIdeal A T) := by
  let := IsFractionRing.mulSemiringAction Γ B (FractionRing B)
  have := IsGaloisGroup.isGalois Γ (FractionRing A) (FractionRing B)
  have := Algebra.isSeparable_tower_bot_of_isSeparable (FractionRing A) (FractionRing S) (FractionRing B)
  have := Algebra.isSeparable_tower_bot_of_isSeparable (FractionRing A) (FractionRing T) (FractionRing B)
  exact differentCoeff_equiv e m

variable (A K N : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field N] [Algebra K N]
    [FiniteDimensional K N] [IsGalois K N] [Algebra A N] [IsScalarTower A K N]
local notation "Norm" => integralClosure A N
local notation "AutN" => Gal(N/K)
local instance conjugateDifferentGlobalAction : MulSemiringAction AutN Norm :=
  IsIntegralClosure.MulSemiringAction A K N Norm
local instance conjugateDifferentCommutes : SMulCommClass AutN A Norm :=
  IsDiscreteValuationRing.smulCommClass_integralClosure A K N Norm
local notation "Fix" Q:arg => FixedPoints.subalgebra A Norm Q

/-- Conjugating an intermediate subgroup and translating the normalization prime by
the same element preserves the original different exponent. -/
theorem originalDifferent_conjugate (m : Ideal Norm) (H : Subgroup AutN) (g : AutN) :
    (original A K N m H).1 =
      (original A K N (g • m) (H.map (MulAut.conj g).toMonoidHom)).1 := by
  let X := Fix H
  let Y := Fix (H.map (MulAut.conj g).toMonoidHom)
  let e : X ≃ₐ[A] Y := conjugateFixedEquiv g H
  obtain ⟨_,_⟩ := subgroup_normal A K N H
  obtain ⟨_,_⟩ := subgroup_normal A K N (H.map (MulAut.conj g).toMonoidHom)
  have : IsDedekindDomain Norm := integralClosure.isDedekindDomain A K N
  have : IsFractionRing Norm N := IsIntegralClosure.isFractionRing_of_finite_extension A K N Norm
  have : Module.IsTorsionFree A N := .trans_faithfulSMul A K N
  have : Module.IsTorsionFree A Norm := Module.IsTorsionFree.of_faithfulSMul Norm A N
  have : Module.IsTorsionFree A X := Module.IsTorsionFree.of_faithfulSMul X A Norm
  have : Module.IsTorsionFree A Y := Module.IsTorsionFree.of_faithfulSMul Y A Norm
  have : Module.IsTorsionFree X Norm := FaithfulSMul.to_isTorsionFree _ _
  have : Module.IsTorsionFree Y Norm := FaithfulSMul.to_isTorsionFree _ _
  have : IsGaloisGroup AutN A Norm := IsGaloisGroup.of_isFractionRing AutN A Norm K N
  have mul := originalCoeff_equiv (B:=↥Norm) (Γ:=AutN) e (m.under (↥X))
  have move : (m.under (↥X)).map e.toRingHom = (g • m).under (↥Y) := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    change e.toRingEquiv x ∈ Ideal.map (e.toRingEquiv : X →+* Y) (m.under (↥X)) ↔
      (e x : Norm) ∈ g • m
    refine (Ideal.apply_mem_of_equiv_iff (I:=m.under (↥X)) (f:=e.toRingEquiv) (x:=x)).trans ?_
    have hx : (e x : Norm) = g • (x : Norm) := by rfl
    rw [hx,Ideal.smul_mem_pointwise_smul_iff]
    rfl
  rw [move] at mul
  exact mul

variable (O : ValuationSubring N) [Algebra A O] [IsScalarTower A O N]
local notation "D" => O.decompositionSubgroup K
local notation "LocalFix" Q:arg => FixedPoints.subalgebra ℤ (↥O) Q

/-- On the original intermediate curve at the branch labelled by gH, the
different exponent is exactly the coefficient in the fixed valuation rings
for the sheet stabilizer, computed in the one chosen prolongation O. -/
theorem originalDifferent_eq_cosetFixedValuation (hn : O ≠ ⊤) [IsDiscreteValuationRing (↥O)]
    (H : Subgroup AutN) (g : AutN) :
    let J := MulAction.stabilizer (D) (QuotientGroup.mk g : AutN ⧸ H)
    let := TauCeti.fixedPointsSubalgebraAlgebra ℤ (↥O) J
    letI := TauCeti.faithfulSMul_fixedPoints_subalgebra ℤ (↥O) J
    letI : Module.IsTorsionFree (LocalFix (D)) (LocalFix J) := FaithfulSMul.to_isTorsionFree _ _
    (original A K N (g⁻¹ • valuationCenter A N O) H).1 =
      multiplicity (maximalIdeal (LocalFix J)) (differentIdeal (LocalFix (D)) (LocalFix J)) := by
  let m := valuationCenter A N O
  let H' := H.map (MulAut.conj g).toMonoidHom
  let z := (QuotientGroup.mk g : AutN ⧸ H)
  let J := MulAction.stabilizer (D) z
  have sheet : MulAction.stabilizer AutN z = H' := by
    have eq : z = g • (QuotientGroup.mk 1 : AutN ⧸ H) := by
      change QuotientGroup.mk g = QuotientGroup.mk (g * 1)
      rw [mul_one]
    rw [eq,MulAction.stabilizer_smul_eq_stabilizer_map_conj,MulAction.stabilizer_quotient]
  have equiv : (MulAction.stabilizer H' m).map H'.subtype = J.map (D).subtype := by
    rw [centerStabilizer_map_subgroup A K N O hn H']
    change (D) ⊓ H' = ((MulAction.stabilizer AutN z).subgroupOf (D)).map (D).subtype
    rw [Subgroup.subgroupOf_map_subtype,sheet,inf_comm]
  have hm : m ≠ ⊥ := (isLocalization_normalizationAtValuation (A:=A) (K:=K) O hn).1
  have move := originalDifferent_conjugate A K N (g⁻¹ • m) H g
  rw [smul_inv_smul] at move
  have top := congrArg Prod.fst (original_eq_inDecomposition A K N m hm H')
  have adjust {U V Y Z : Subgroup AutN} (hu : U = Y) (hv : V = Z) (h : U ≤ V) (k : Y ≤ Z) :
      (inDecomposition A K N m h).1 = (inDecomposition A K N m k).1 := by cases hu; cases hv; rfl
  exact move.trans (top.trans ((adjust equiv (decomposition_eq_centerStabilizer A K N O hn).symm
    _ (Subgroup.map_subtype_le J)).trans (inDecomposition_eq_fixedValuationDifferent A K N O hn J)))

omit [IsDomain A] [IsDiscreteValuationRing A] [FiniteDimensional K N] in
/-- The prime in the preceding computation is the contracted maximal ideal of the
actual translated valuation whenever it is supplied as an A-algebra over N. -/
theorem translatedValuationCenter (g : AutN) [Algebra A (↥(g⁻¹ • O))]
    [IsScalarTower A (↥(g⁻¹ • O)) N] :
    valuationCenter A N (g⁻¹ • O) = g⁻¹ • valuationCenter A N O :=
  (isCenteredAt_valuationCenter A N (g⁻¹ • O)).unique (isCenteredAt_cosetTranslate A K N O g)

end DimensionGrowth.Fourier.NormalizationBranch

namespace DimensionGrowth.Fourier.NormalizationBranch
open scoped Pointwise WithZero
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- At every sheet of the original intermediate cover, compute the original branch
different from the one normalized valuation used in the permutation conductor. -/
theorem originalDifferent_eq_subgroupDifferentMultiplicity (A K N : Type) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field N] [Algebra K N] [FiniteDimensional K N] [IsGalois K N] [Algebra A N]
    [IsScalarTower A K N] (w : Valuation N ℤᵐ⁰) (nw : Function.Surjective w)
    [Algebra A (↥w.valuationSubring)] [IsScalarTower A (↥w.valuationSubring) N]
    (H : Subgroup Gal(N/K)) (g : Gal(N/K))
    [Algebra A (↥(g⁻¹ • w.valuationSubring))] [IsScalarTower A (↥(g⁻¹ • w.valuationSubring)) N] :
    (original A K N (valuationCenter A N (g⁻¹ • w.valuationSubring)) H).1 =
      subgroupDifferentMultiplicity w nw
        (MulAction.stabilizer (w.valuationSubring.decompositionSubgroup K)
          (QuotientGroup.mk g : Gal(N/K) ⧸ H)) := by
  have : Nontrivial w.valueGroup := w.nontrivial_valueGroup_of_surjective nw
  have : IsDiscreteValuationRing (↥w.valuationSubring) := w.valuationSubring_isDiscreteValuationRing
  rw [translatedValuationCenter A K N w.valuationSubring g]
  exact originalDifferent_eq_cosetFixedValuation A K N w.valuationSubring
    (w.valuationSubring_ne_top_of_surjective nw) H g
end DimensionGrowth.Fourier.NormalizationBranch
