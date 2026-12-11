/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierValuationCenterStabilizer
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Ramification.FourierFixedBranchLocalization
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupDifferentTower
public import TauCeti.RingTheory.DedekindDomain.Different.Localization
import TauCeti.RingTheory.Valuation.RamificationGroup
import all DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierValuationCenterStabilizer
import all DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierValuationBranchCenter
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Ramification.FourierFixedBranchLocalization
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Ramification.FourierFixedBranchNormalization
import all StacksFrontier.RingTheory.DiscreteValuationRing.Inertia.DecompositionTower

/-! The different of the two fixed rings at the prolongation. -/
public noncomputable section
namespace DimensionGrowth.Fourier.NormalizationBranch
open IsLocalRing IsLocalization IsFractionRing IsScalarTower
open scoped Pointwise nonZeroDivisors
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

private theorem intermediateFractionSeparable (R S B Γ : Type*) [CommRing R] [CommRing S]
    [CommRing B] [IsDomain R] [IsDomain S] [IsDomain B] [Algebra R S] [Algebra S B]
    [Algebra R B] [IsScalarTower R S B] [Module.IsTorsionFree R S] [Module.IsTorsionFree S B]
    [Module.IsTorsionFree R B] [Group Γ] [Finite Γ] [MulSemiringAction Γ B] [IsGaloisGroup Γ R B] :
    Algebra.IsSeparable (FractionRing R) (FractionRing S) := by
  let := IsFractionRing.mulSemiringAction Γ B (FractionRing B)
  have := IsGaloisGroup.isGalois Γ (FractionRing R) (FractionRing B)
  exact Algebra.isSeparable_tower_bot_of_isSeparable (FractionRing R) (FractionRing S) (FractionRing B)

/-- Compare two actual prime localizations in a finite Dedekind extension when the
upper localization uses denominators from the lower ring. -/
private theorem localizedDifferentCoeff (R S V T B Γ : Type*) [CommRing R] [CommRing S]
    [CommRing V] [CommRing T] [IsDedekindDomain R] [IsDedekindDomain S]
    [IsDomain V] [IsDiscreteValuationRing V] [IsDomain T] [IsDiscreteValuationRing T]
    [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
    [Algebra V T] [Module.Finite V T] [Module.IsTorsionFree V T]
    [Algebra R V] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [IsScalarTower R V T]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [IsLocalization.AtPrime V p]
    [IsLocalization.AtPrime T q] [IsLocalization (Algebra.algebraMapSubmonoid S p.primeCompl) T]
    [CommRing B] [IsDomain B] [Algebra S B] [Algebra R B] [IsScalarTower R S B]
    [Module.IsTorsionFree S B] [Module.IsTorsionFree R B] [Group Γ] [Finite Γ] [MulSemiringAction Γ B]
    [IsGaloisGroup Γ R B] :
    multiplicity q (differentIdeal R S) = multiplicity (maximalIdeal T) (differentIdeal V T) := by
  have := intermediateFractionSeparable R S B Γ
  let K := FractionRing R
  let L := FractionRing S
  let M := p.primeCompl
  let M' := Algebra.algebraMapSubmonoid S M
  have hm : M ≤ R⁰ := p.primeCompl_le_nonZeroDivisors
  have hm' : M' ≤ S⁰ := algebraMapSubmonoid_le_nonZeroDivisors_of_faithfulSMul S hm
  let f : V →+* K := IsLocalization.map _ (M:=M) (T:=R⁰) (RingHom.id R) hm
  let t : T →+* L := IsLocalization.map _ (M:=M') (T:=S⁰) (RingHom.id S) hm'
  let := f.toAlgebra
  let := t.toAlgebra
  have : IsScalarTower R V K := localization_isScalarTower_of_submonoid_le V K _ _ hm
  have : IsScalarTower S T L := localization_isScalarTower_of_submonoid_le T L _ _ hm'
  have : IsFractionRing V K := isFractionRing_of_isDomain_of_isLocalization M V K
  have : IsFractionRing T L := isFractionRing_of_isDomain_of_isLocalization M' T L
  let := ((algebraMap K L).comp f).toAlgebra
  have : IsScalarTower V K L := .of_algebraMap_eq' rfl
  have : IsScalarTower R T L := .of_algebraMap_eq' (by
    rw [algebraMap_eq R S T, ← RingHom.comp_assoc, ← algebraMap_eq S T L, ← algebraMap_eq])
  have : IsScalarTower V T L := by
    apply IsScalarTower.of_algebraMap_eq'
    apply IsLocalization.ringHom_ext M
    rw [algebraMap_eq V K L, RingHom.comp_assoc, RingHom.comp_assoc,
      ← algebraMap_eq R V K, ← algebraMap_eq R V T, ← algebraMap_eq, ← algebraMap_eq]
  have : IsIntegralClosure S R L := IsIntegralClosure.of_isIntegrallyClosed _ _ _
  have : IsIntegralClosure T V L := IsIntegralClosure.of_isIntegrallyClosed _ _ _
  have : Algebra.IsAlgebraic K L := isAlgebraic_of_isFractionRing R S ..
  have : IsLocalization (Algebra.algebraMapSubmonoid S R⁰) L := IsIntegralClosure.isLocalization R K L S
  have : FiniteDimensional K L := .of_isLocalization R S R⁰
  have eq := TauCeti.multiplicity_differentIdeal_eq_multiplicity_under (K:=K) (L:=L) (M:=M)
    (R:=R) (S:=S) (Rₘ:=V) (Sₘ:=T) (IsDiscreteValuationRing.maximalIdeal T).ne_bot
  change multiplicity (maximalIdeal T) _ = multiplicity ((maximalIdeal T).under S) _ at eq
  rw [IsLocalization.AtPrime.under_maximalIdeal T q] at eq
  exact eq.symm

private def subringCoeff {A B : Type*} [CommRing A] [CommRing B] [IsDomain B]
    [Algebra A B] (R S : Subalgebra A B) (h : R ≤ S) (d : IsDedekindDomain S) (q : Ideal B) :
    ℕ :=
  let := (Subalgebra.inclusion h).toAlgebra
  haveI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (fun _ _ e ↦ Subtype.ext (congrArg (fun z : S ↦ (z : B)) e))
  haveI : Module.IsTorsionFree R S := FaithfulSMul.to_isTorsionFree _ _
  multiplicity (q.under (↥S)) (differentIdeal (↥R) (↥S))

variable (A K N : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field N] [Algebra K N]
    [FiniteDimensional K N] [IsGalois K N] [Algebra A N] [IsScalarTower A K N]
local notation "Norm" => integralClosure A N
local notation "AutN" => Gal(N/K)
local instance fixedValuationGlobalAction : MulSemiringAction AutN Norm :=
  IsIntegralClosure.MulSemiringAction A K N Norm
local instance fixedValuationCommutes : SMulCommClass AutN A Norm :=
  IsDiscreteValuationRing.smulCommClass_integralClosure A K N Norm
variable (O : ValuationSubring N) [Algebra A O] [IsScalarTower A O N]
local notation "D" => O.decompositionSubgroup K
local notation "Fix" Q:arg => FixedPoints.subalgebra A Norm Q
local notation "LocalFix" Q:arg => FixedPoints.subalgebra ℤ (↥O) Q
/-- On the chosen prolongation the different exponent in the global fixed normalization
tower is the coefficient of the different of the actual invariant valuation rings. -/
theorem inDecomposition_eq_fixedValuationDifferent (hn : O ≠ ⊤) [IsDiscreteValuationRing (↥O)]
    (J : Subgroup (D)) :
    let := TauCeti.fixedPointsSubalgebraAlgebra ℤ (↥O) J
    letI := TauCeti.faithfulSMul_fixedPoints_subalgebra ℤ (↥O) J
    letI : Module.IsTorsionFree (LocalFix (D)) (LocalFix J) := FaithfulSMul.to_isTorsionFree _ _
    (inDecomposition A K N (valuationCenter A N O) (Subgroup.map_subtype_le J)).1 =
      multiplicity (maximalIdeal (LocalFix J)) (differentIdeal (LocalFix (D)) (LocalFix J)) := by
  let m := valuationCenter A N O
  let R := Fix (D)
  let S := Fix J
  let S' := Fix (J.map (D).subtype)
  let V := LocalFix (D)
  let T := LocalFix J
  let := TauCeti.fixedPointsSubalgebraAlgebra ℤ (↥O) J
  let := TauCeti.faithfulSMul_fixedPoints_subalgebra ℤ (↥O) J
  let : Module.IsTorsionFree V T := FaithfulSMul.to_isTorsionFree _ _
  have same : S' = S := by
    ext b
    constructor
    · exact fun hb j ↦ hb ⟨(j.val : AutN),⟨j.val,j.property,rfl⟩⟩
    · rintro hb ⟨_,j,hj,rfl⟩
      exact hb (⟨j,hj⟩ : J)
  let h : R ≤ S := fun b hb j ↦ hb j.val
  let h' : R ≤ S' := fun b hb j ↦ hb ⟨j.val, Subgroup.map_subtype_le J j.property⟩
  obtain ⟨hr,fr⟩ := subgroup_normal A K N (D)
  obtain ⟨hs',fs'⟩ := subgroup_normal A K N (J.map (D).subtype)
  have hs : IsDedekindDomain (↥S) := same ▸ hs'
  have : Module.Finite A S := same ▸ fs'
  have congr_coeff {X Y : Subalgebra A Norm} (e : X = Y) (hx : R ≤ X) (hy : R ≤ Y)
      (dx : IsDedekindDomain X) (dy : IsDedekindDomain Y) :
      subringCoeff R X hx dx m = subringCoeff R Y hy dy m := by cases e; rfl
  have e := congr_coeff same h' h hs' hs
  change subringCoeff R S' h' hs' m = _
  rw [e]
  let := (Subalgebra.inclusion h).toAlgebra
  have : IsScalarTower A R S := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R S Norm := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite R S := Module.Finite.of_restrictScalars_finite A _ _
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (fun _ _ e ↦ Subtype.ext (congrArg (fun z : S ↦ (z : Norm)) e))
  have : Module.IsTorsionFree R S := FaithfulSMul.to_isTorsionFree _ _
  let := (normalizationToValuation (A:=A) O).toAlgebra
  have eqv (g : (D)) (b : Norm) : g • algebraMap Norm O b = algebraMap Norm O (g • b) := by
    apply Subtype.ext
    exact (algebraMap.smul' g.val b N).symm
  have stable (g : (D)) : g • m = m := by
    exact (decomposition_eq_centerStabilizer A K N O hn).le g.property
  let := (invariantLocalizationMap (A:=A) eqv).toAlgebra
  let := (invariantLocalizationMap (A:=A) (G:=J) (fun j b ↦ eqv j.val b)).toAlgebra
  let := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S T := .of_algebraMap_eq' rfl
  have : IsScalarTower R V T := .of_algebraMap_eq fun b ↦ Subtype.ext <|
    (TauCeti.coe_algebraMap_fixedPoints_subalgebra J (algebraMap R V b)).symm
  have : IsLocalization.AtPrime (↥O) m := (isLocalization_normalizationAtValuation (A:=A) (K:=K) O hn).2
  have : IsLocalization.AtPrime (↥V) (m.under (↥R)) := isLocalization_invariantBranch (A:=A) eqv m stable
  have : IsLocalization.AtPrime (↥T) (m.under (↥S)) :=
    isLocalization_invariantBranch (A:=A) (G:=J) (fun j b ↦ eqv j.val b) m (fun j ↦ stable j.val)
  have : IsLocalization (Algebra.algebraMapSubmonoid (↥S) (m.under (↥R)).primeCompl) (↥T) :=
    isLocalization_invariantSubgroupTower (A:=A) eqv m stable J
  have : Module.Finite V T := TauCeti.FixedPoints.moduleFinite_subalgebra_of_le ℤ (↥O) J
  have : IsDedekindDomain Norm := integralClosure.isDedekindDomain A K N
  have : IsFractionRing Norm N := IsIntegralClosure.isFractionRing_of_finite_extension A K N Norm
  have : Module.IsTorsionFree A N := .trans_faithfulSMul A K N
  have : Module.IsTorsionFree A Norm := Module.IsTorsionFree.of_faithfulSMul Norm A N
  have : IsGaloisGroup AutN A Norm := IsGaloisGroup.of_isFractionRing AutN A Norm K N
  have : IsGaloisGroup (D) R Norm := inferInstanceAs (IsGaloisGroup (D) (Fix (D)) Norm)
  have : Module.IsTorsionFree R Norm := FaithfulSMul.to_isTorsionFree _ _
  have : Module.IsTorsionFree S Norm := FaithfulSMul.to_isTorsionFree _ _
  exact localizedDifferentCoeff (↥R) (↥S) (↥V) (↥T) (↥Norm) (D) (m.under (↥R)) (m.under (↥S))

end DimensionGrowth.Fourier.NormalizationBranch
