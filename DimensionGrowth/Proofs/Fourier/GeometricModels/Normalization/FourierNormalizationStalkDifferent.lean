/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierBranchStalkSquare
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Ramification.FourierLocalBranchMultiplicity
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierValuationBranchCenter
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Ramification.FourierSemilocalBranchGenerator

/-! The local different of a localization of a Dedekind normalization, including
when this particular local ring is not finite over the base DVR. -/
public noncomputable section
open Algebra Polynomial IsLocalRing
namespace DimensionGrowth.Fourier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (A K L C W : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [IsAlgClosed (ResidueField A)] [Field K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [CommRing C] [IsDedekindDomain C] [Algebra A C] [Algebra C L] [IsScalarTower A C L]
  [Module.IsTorsionFree A C] [Module.Finite A C] [IsIntegralClosure C A L]
  [CommRing W] [Algebra A W] [Algebra C W] [IsScalarTower A C W]
  (q : Ideal C) [q.IsMaximal] [IsLocalization.AtPrime W q]

include q K L in
/-- At a specified prime over the algebraically closed residue of the base DVR, the zeroth
Fitting ideal of its actual local Kähler module is the localized trace different. -/
theorem localNormalization_fittingDifferent [Module.Finite W Ω[W⁄A]] :
    fittingIdeal (R:=W) (M:=Ω[W⁄A]) 0 = (differentIdeal A C).map (algebraMap C W) := by
  have : IsFractionRing C L := IsIntegralClosure.isFractionRing_of_finite_extension A K L C
  obtain ⟨z,hz⟩ := exists_branchLocalGenerator (A:=A) q
  let T := Algebra.adjoin A ({z} : Set C)
  let t : T := ⟨z,Algebra.self_mem_adjoin_singleton A z⟩
  have ic := IsIntegralClosure.isIntegral A L z
  have iz : IsIntegral A t := (isIntegral_algHom_iff (T.val) Subtype.val_injective).mp ic
  have gen : Algebra.adjoin A {t} = ⊤ := by
    have h := (Algebra.adjoin.powerBasis' ic).adjoin_gen_eq_top
    rwa [Algebra.adjoin.powerBasis'_gen] at h
  have : Module.Finite A T := Module.Finite.of_basis (Algebra.adjoin.powerBasis' ic).basis
  let := branchLocalization_of_conductor q hz W
  have : Algebra.FormallyEtale T W :=
    .of_isLocalization (q.comap (algebraMap T C)).primeCompl
  have inj : Function.Injective (algebraMap T C) := Subtype.val_injective
  have : FaithfulSMul A T := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (fun x y h ↦ FaithfulSMul.algebraMap_injective A C (congrArg Subtype.val h))
  have : Module.IsTorsionFree A T := FaithfulSMul.to_isTorsionFree _ _
  have hm : minpoly A t = minpoly A z := (minpoly.algebraMap_eq (A := A) inj t).symm
  have fiteq := fittingDifferent_etaleSquare A T A W
  rw [fittingIdeal_zero_eq_annihilator_of_span_singleton_eq_top
    (KaehlerDifferential.span_singleton_D_eq_top_of_adjoin_eq_top gen),
    KaehlerDifferential.annihilator_eq_span_aeval_derivative_minpoly iz gen,Ideal.map_span,
    Set.image_singleton,hm] at fiteq
  have prim := branchPrimitive_of_conductor K L (fun h ↦ hz (h ▸ bot_le))
  have g := congrArg (Ideal.map (algebraMap C W)) (conductor_mul_differentIdeal A K L z prim)
  rw [Ideal.map_mul,IsLocalization.AtPrime.map_eq_top_of_not_le W hz,Ideal.top_mul,Ideal.map_span,
    Set.image_singleton] at g
  rw [←fiteq,g,IsScalarTower.algebraMap_apply T C W]
  have eq := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom A T C) t (derivative (minpoly A z))
  rw [show algebraMap T C ((aeval t) (derivative (minpoly A z))) = (aeval z) (derivative (minpoly A z)) from eq.symm]

include K L in
/-- The length used by the original geometric multiplicity equals the coefficient
of the Dedekind different at this prime of the integral closure. -/
theorem localNormalization_kaehlerLength [Module.Finite W Ω[W⁄A]] [IsLocalRing W] (hq : q ≠ ⊥) :
    (Module.length W (W ⧸ fittingIdeal (R:=W) (M:=Ω[W⁄A]) 0)).toNat =
      multiplicity q (differentIdeal A C) := by
  rw [localNormalization_fittingDifferent A K L C W q]
  exact branchLength_eq_primeMultiplicity q hq _ (TauCeti.differentIdeal_ne_bot_of_isSeparable (K:=K) (L:=L))

end DimensionGrowth.Fourier
