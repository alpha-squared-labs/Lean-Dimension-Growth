/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.RingTheory.Valuation.Integral
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! A nontrivial valuation on a curve function field which contains the normalization
is the localization of that normalization at its actual centre. -/
public noncomputable section
namespace DimensionGrowth.Fourier
namespace NormalizationBranch
open IsDedekindDomain IsLocalRing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L]
  [Algebra B L] [IsFractionRing B L] (O : ValuationSubring L)
  [Algebra B O] [IsScalarTower B O L]

omit [IsDedekindDomain B] [IsFractionRing B L] in
/-- A denominator outside the centre of a valuation ring is already a unit in it. -/
private theorem div_mem_of_outside_center (a s : B)
    (hs : s ∉ (maximalIdeal O).under B) :
    algebraMap B L a / algebraMap B L s ∈ O := by
  have hu : IsUnit (algebraMap B O s) := (IsLocalRing.notMem_maximalIdeal).mp hs
  obtain ⟨u,hu⟩ := hu
  have hs0 : algebraMap B L s ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply B O L,←hu]
    exact (u.isUnit.map (algebraMap O L)).ne_zero
  let z : O := algebraMap B O a * ↑u⁻¹
  have hz : (z:L) = algebraMap B L a / algebraMap B L s := by
    apply (eq_div_iff hs0).mpr
    rw [IsScalarTower.algebraMap_apply B O L a,IsScalarTower.algebraMap_apply B O L s,←hu]
    change algebraMap O L z * algebraMap O L (u:O) = algebraMap O L (algebraMap B O a)
    rw [←map_mul]
    simp [z,mul_assoc]
  exact hz ▸ z.property

/-- The centre is nonzero and the branch localization is precisely O, even when
there are other primes over the same base point. -/
theorem isLocalization_at_valuationCenter (nontrivial : O ≠ ⊤) :
    (maximalIdeal O).under B ≠ ⊥ ∧ IsLocalization.AtPrime (↥O) ((maximalIdeal O).under B) := by
  let m := (maximalIdeal O).under B
  have hne : m ≠ ⊥ := by
    intro h
    apply nontrivial
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨a,s,hs,rfl⟩ := IsFractionRing.div_surjective (A:=B) x
    exact div_mem_of_outside_center O a s (by change s ∉ m; simpa [h] using hs)
  refine ⟨hne,?_⟩
  let q : HeightOneSpectrum B := ⟨m,inferInstance,hne⟩
  let _ : Algebra B (q.valuationSubringAtPrime L) := inferInstance
  have loc : IsLocalization q.asIdeal.primeCompl (q.valuationSubringAtPrime L) :=
    Localization.subalgebra.isLocalization_ofField L q.asIdeal.primeCompl _
  have hle : q.valuationSubringAtPrime L ≤ O := by
    rintro x ⟨a,s,hs,rfl⟩
    simpa only [div_eq_mul_inv] using div_mem_of_outside_center O a s hs
  have he := (q.valuationSubringAtPrime L).eq_of_le_of_ne_top hle nontrivial
  have e : (q.valuationSubringAtPrime L) ≃ₐ[B] O :=
    AlgEquiv.ofCommutes (RingEquiv.subringCongr (congrArg ValuationSubring.toSubring he)) (by
      intro b
      apply Subtype.ext
      change algebraMap B L b = algebraMap O L (algebraMap B O b)
      exact IsScalarTower.algebraMap_apply B O L b)
  exact IsLocalization.isLocalization_of_algEquiv q.asIdeal.primeCompl e


section Normalization
variable {A K N : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
 [Field K] [Field N] [Algebra A K] [IsFractionRing A K] [Algebra K N] [FiniteDimensional K N]
 [Algebra.IsSeparable K N] [Algebra A N] [IsScalarTower A K N]
 (V : ValuationSubring N) [Algebra A V] [IsScalarTower A V N]

/-- Inclusion of the whole normalization into a valuation ring above A. -/
def normalizationToValuation : integralClosure A N →+* V :=
  ((integralClosure A N).val.toRingHom).codRestrict V.toSubring (fun x ↦ by
    obtain ⟨v,hv⟩ := (IsIntegrallyClosed.isIntegral_iff (R:=V) (K:=N)).mp
      (x.property.tower_top (A:=V))
    change (x : N) ∈ V
    rw [← hv]
    exact v.property)

include K in
/-- The actual branch at a valuation of the common field is the localization
of the integral closure in that field at the contraction of its maximal ideal. -/
theorem isLocalization_normalizationAtValuation (hn : V ≠ ⊤) :
    letI := (normalizationToValuation (A:=A) V).toAlgebra
    let m := (maximalIdeal V).under (integralClosure A N)
    m ≠ ⊥ ∧ IsLocalization.AtPrime (↥V) m := by
  let := (normalizationToValuation (A:=A) V).toAlgebra
  have : IsScalarTower (integralClosure A N) V N := .of_algebraMap_eq fun _ ↦ rfl
  have : IsDedekindDomain (integralClosure A N) := integralClosure.isDedekindDomain A K N
  have : IsFractionRing (integralClosure A N) N :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K N (integralClosure A N)
  exact isLocalization_at_valuationCenter (B:=integralClosure A N) V hn
end Normalization

end NormalizationBranch
end DimensionGrowth.Fourier
