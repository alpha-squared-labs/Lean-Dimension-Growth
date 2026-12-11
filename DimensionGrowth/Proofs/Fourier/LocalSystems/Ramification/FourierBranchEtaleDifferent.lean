/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Ramification.FourierDecompositionBranchDifferent
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Ramification.FourierBranchKaehlerDifferent
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import StacksFrontier.RingTheory.DiscreteValuationRing.RamificationIndex
public import StacksFrontier.RingTheory.Kaehler.EtaleTransport
public import StacksFrontier.RingTheory.Fitting.Basic
public import StacksFrontier.RingTheory.DiscreteValuationRing.Inertia.InvariantRing
import all StacksFrontier.RingTheory.DiscreteValuationRing.Inertia.DecompositionTower

/-! The different in an intermediate normalization, compared on the actual
decomposition-ring localization by étale transport. -/
public noncomputable section
namespace DimensionGrowth.Fourier
open Module IsDedekindDomain
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A decomposition-ring stalk over a semilocal base is étale even in wild
residue characteristic. No finiteness of the branch local ring as a module
over the base is needed. -/
theorem etale_decompositionBranch (A R B G : Type*) [CommRing A] [CommRing R] [CommRing B]
    [IsDedekindDomain A] [IsDedekindDomain R] [IsDedekindDomain B]
    [Algebra A R] [Algebra R B] [Algebra A B] [IsScalarTower A R B]
    [Module.Finite A R] [Module.Finite R B] [Module.IsTorsionFree A R]
    [Module.IsTorsionFree R B] [Module.IsTorsionFree A B] [Finite (PrimeSpectrum R)]
    [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
    (m : Ideal B) [m.IsMaximal] [IsGaloisGroup (MulAction.stabilizer G m) R B] :
    Algebra.Etale A (Localization.AtPrime (m.under R)) := by
  have : Module.Finite A B := .trans R B
  let q := m.under R
  have : q.IsMaximal := Ideal.IsMaximal.under R m
  have : (q.under A).IsMaximal := Ideal.IsMaximal.under A q
  obtain ⟨he,hf⟩ := IsDiscreteValuationRing.ramificationIdx_and_inertiaDeg_eq_one_of_stabilizer A R B G m
  let := Ideal.Quotient.field (q.under A)
  let := Ideal.Quotient.field q
  have : Algebra.IsSeparable (A ⧸ q.under A) (R ⧸ q) :=
    IsDiscreteValuationRing.isSeparable_of_nonempty_algEquiv
      (IsDiscreteValuationRing.nonempty_algEquiv_of_inertiaDeg_eq_one (q.under A) q hf)
  exact IsDiscreteValuationRing.etale_atPrime_of_ramificationIdx_eq_one (q.under A) q he

/-- Pulling a branch differential to an étale decomposition-ring localization
and replacing its base by an unramified decomposition-ring localization preserves
the actual zeroth Fitting ideal used for the geometric different. -/
theorem fittingDifferent_etaleSquare (A M R T : Type) [CommRing A] [CommRing M] [CommRing R]
    [CommRing T] [Algebra A M] [Algebra A R] [Algebra A T] [Algebra M T] [Algebra R T]
    [IsScalarTower A M T] [IsScalarTower A R T] [Algebra.FormallyUnramified A R]
    [Algebra.FormallyEtale M T] [Module.Finite M Ω[M⁄A]] [Module.Finite T Ω[T⁄R]] :
    (fittingIdeal (R:=M) (M:=Ω[M⁄A]) 0).map (algebraMap M T) =
      fittingIdeal (R:=T) (M:=Ω[T⁄R]) 0 := by
  let e := (KaehlerDifferential.isBaseChange_of_formallyEtale A M T).equiv
  let h := e.trans (Stacks.KaehlerDifferential.baseEquiv A R T)
  have bc := (fittingIdeal_basic_properties.{0,0,0,0} (R:=M) (M:=Ω[M⁄A])).2.2.1 T 0
  exact bc.symm.trans (fittingIdeal_eq_of_linearEquiv h 0)


section LocalBranch
variable (A M R S B V T G : Type)
    [CommRing A] [CommRing M] [CommRing R] [CommRing S] [CommRing B] [CommRing V] [CommRing T]
    [IsDedekindDomain A] [IsDedekindDomain M] [IsDedekindDomain R] [IsDedekindDomain S]
    [IsDedekindDomain B] [Algebra A M] [Algebra A R] [Algebra A B] [Algebra M B]
    [Algebra M S] [Algebra R B] [Algebra S B]
    [IsScalarTower A R B] [IsScalarTower M S B] [Algebra A V] [Algebra R V]
    [Algebra A T] [Algebra V T] [Algebra M T] [Algebra S T] [IsScalarTower A R V]
    [IsScalarTower A M T] [IsScalarTower A V T] [IsScalarTower M S T]
    [Module.Finite A M] [Module.Finite A R] [Module.Finite M S] [Module.Finite S B]
    [Module.Finite R B] [Module.IsTorsionFree A B] [Module.IsTorsionFree A R]
    [Module.IsTorsionFree M B] [Module.IsTorsionFree R B] [Module.IsTorsionFree S B]
    [Module.IsTorsionFree M S] [Finite (PrimeSpectrum R)] [Finite (PrimeSpectrum S)]
    [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
    (H : Subgroup G) [IsGaloisGroup H M B] (m : Ideal B) [m.IsMaximal]
    [IsGaloisGroup (MulAction.stabilizer G m) R B]
    [IsGaloisGroup (MulAction.stabilizer H m) S B]
    [IsLocalization.AtPrime V (m.under R)] [IsLocalization.AtPrime T (m.under S)]

include A M R S B V T G H m in
/-- For a not necessarily normal intermediate subgroup, compare the original
Kähler different with the Kähler different of the two local fixed rings.
The source may have several primes above the chosen base prime. -/
theorem intermediateBranch_fittingDifferent [Module.Finite T Ω[T⁄V]] :
    (fittingIdeal (R:=M) (M:=Ω[M⁄A]) 0).map (algebraMap M T) =
      fittingIdeal (R:=T) (M:=Ω[T⁄V]) 0 := by
  have : Algebra.Etale A (Localization.AtPrime (m.under R)) := etale_decompositionBranch A R B G m
  have : Algebra.Etale M (Localization.AtPrime (m.under S)) := etale_decompositionBranch M S B H m
  let ev := IsLocalization.algEquiv (m.under R).primeCompl (Localization.AtPrime (m.under R)) V
  let et := IsLocalization.algEquiv (m.under S).primeCompl (Localization.AtPrime (m.under S)) T
  have : Algebra.Etale A V := Algebra.Etale.of_equiv (ev.restrictScalars A)
  have : Algebra.Etale M T := Algebra.Etale.of_equiv (et.restrictScalars M)
  exact fittingDifferent_etaleSquare A M V T

variable (W : Type) [CommRing W] [Algebra A W] [Algebra M W] [Algebra W T]
    [IsScalarTower A M W] [IsScalarTower M W T]
    [IsLocalization.AtPrime W (m.under M)]
    [IsDomain V] [IsDomain T] [IsDiscreteValuationRing V] [IsDiscreteValuationRing T]
    [Module.Finite V T] [Module.IsTorsionFree V T] [IsLocalHom (algebraMap V T)]
    [Algebra.IsSeparable (IsLocalRing.ResidueField V) (IsLocalRing.ResidueField T)]
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
variable [Algebra.IsSeparable (FractionRing V) (FractionRing T)]

include A M R S B V T G H m W in
/-- Extend the geometric different of the chosen branch W to the common
local decomposition model T. Its image is the trace different of T over V,
with finiteness required only for T/V. -/
theorem localBranchKaehler_eq_decompositionDifferent [Module.Finite W Ω[W⁄A]] :
    (fittingIdeal (R:=W) (M:=Ω[W⁄A]) 0).map (algebraMap W T) = differentIdeal V T := by
  have : Algebra.FormallyEtale M W := Algebra.FormallyEtale.of_isLocalization (m.under M).primeCompl
  have hw := fittingDifferent_etaleSquare A M A W
  rw [←hw,Ideal.map_map,←IsScalarTower.algebraMap_eq M W T]
  exact (intermediateBranch_fittingDifferent A M R S B V T G H m).trans
    (finiteDVR_fittingDifferent_eq_differentIdeal V T)

include A M R S B V T G H m W in
/-- The length of the original local Kähler different agrees with the
multiplicity of the common fixed-ring different. The local ring of the original branch may be nonfinite
over the base. The finite local extension used here is T/V. -/
theorem localBranchKaehlerLength_eq_decompositionDifferent [Module.Finite W Ω[W⁄A]]
    [IsDomain W] [IsDiscreteValuationRing W] [IsLocalHom (algebraMap W T)] :
    (Module.length W (W ⧸ fittingIdeal (R:=W) (M:=Ω[W⁄A]) 0)).toNat =
      multiplicity (IsLocalRing.maximalIdeal T) (differentIdeal V T) := by
  let I := fittingIdeal (R:=W) (M:=Ω[W⁄A]) 0
  have hi := localBranchKaehler_eq_decompositionDifferent A M R S B V T G H m W
  change I.map (algebraMap W T) = differentIdeal V T at hi
  have : Algebra.Etale M (Localization.AtPrime (m.under S)) := etale_decompositionBranch M S B H m
  let e := IsLocalization.algEquiv (m.under S).primeCompl (Localization.AtPrime (m.under S)) T
  have : Algebra.Etale M T := Algebra.Etale.of_equiv (e.restrictScalars M)
  have : Algebra.FormallyUnramified W T := .of_restrictScalars M _ _
  have : Algebra.EssFiniteType W T := .of_comp M _ _
  have hrad := Algebra.FormallyUnramified.map_maximalIdeal (R:=W) (S:=T)
  have nz : I ≠ ⊥ := by
    intro h
    rw [h,Ideal.map_bot] at hi
    exact differentIdeal_ne_bot hi.symm
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible W
  obtain ⟨n,hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible nz hπ
  rw [← Ideal.span_singleton_pow,←hπ.maximalIdeal_eq] at hn
  change (Module.length W (W ⧸ I)).toNat = _
  rw [hn,IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,ENat.toNat_natCast]
  rw [←hi,hn,Ideal.map_pow,hrad]
  exact (multiplicity_pow_self_of_prime
    (Ideal.prime_of_isPrime (IsDiscreteValuationRing.maximalIdeal T).ne_bot inferInstance) n).symm

include A M R S B V T G H m W in
omit [Algebra A M] [IsScalarTower A M T] [Module.Finite A M]
  [IsScalarTower A M W] [IsLocalization.AtPrime W (m.under M)]
  [Algebra.IsSeparable (IsLocalRing.ResidueField V) (IsLocalRing.ResidueField T)]
  [Algebra.IsSeparable (FractionRing V) (FractionRing T)] in
/-- The index of the original branch, with the curve's ramification convention,
equals the index defined by the maximal ideal of the common fixed-ring model. -/
theorem localBranchIndex_eq_decompositionIndex [IsDiscreteValuationRing A]
    [IsDomain W] [IsDiscreteValuationRing W] [FaithfulSMul A W]
    [IsLocalHom (algebraMap A V)] [IsLocalHom (algebraMap W T)] [IsScalarTower A W T] :
    Stacks.DiscreteValuationRing.Ramification.ramificationIdx A W =
      (IsLocalRing.maximalIdeal T).ramificationIdx V := by
  have : Algebra.Etale A (Localization.AtPrime (m.under R)) := etale_decompositionBranch A R B G m
  have : Algebra.Etale M (Localization.AtPrime (m.under S)) := etale_decompositionBranch M S B H m
  let ev := IsLocalization.algEquiv (m.under R).primeCompl (Localization.AtPrime (m.under R)) V
  let et := IsLocalization.algEquiv (m.under S).primeCompl (Localization.AtPrime (m.under S)) T
  have : Algebra.Etale A V := Algebra.Etale.of_equiv (ev.restrictScalars A)
  have : Algebra.Etale M T := Algebra.Etale.of_equiv (et.restrictScalars M)
  have : Algebra.FormallyUnramified W T := .of_restrictScalars M _ _
  have : Algebra.EssFiniteType W T := .of_comp M _ _
  have h := congrArg (Ideal.map (algebraMap W T))
    (Stacks.DiscreteValuationRing.Ramification.map_maximalIdeal_eq_maximalIdeal_pow_ramificationIdx A W)
  rw [Ideal.map_map,←IsScalarTower.algebraMap_eq,IsScalarTower.algebraMap_eq A V T,←Ideal.map_map,
    Algebra.FormallyUnramified.map_maximalIdeal (R:=A) (S:=V),Ideal.map_pow,
    Algebra.FormallyUnramified.map_maximalIdeal (R:=W) (S:=T),
    Stacks.DiscreteValuationRing.Ramification.map_maximalIdeal_eq_maximalIdeal_pow_ramificationIdx V T] at h
  have idx := congrArg (fun I : Ideal T ↦ (Module.length T (T ⧸ I)).toNat) h.symm
  simp only [IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,ENat.toNat_natCast] at idx
  exact idx.trans ((IsLocalRing.maximalIdeal V).ramificationIdx'_eq_ramificationIdx
    (IsLocalRing.maximalIdeal T) (IsDiscreteValuationRing.maximalIdeal V).ne_bot)

end LocalBranch
end DimensionGrowth.Fourier
