/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveNormalizedFibres
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveDoubleContactInterpolation
public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.RingTheory.DedekindDomain.RamificationLocus
public import Mathlib.RingTheory.Polynomial.Ideal

/-! Cofinitely many scalar fibres of a finite separable Dedekind chart
consist of simple zeros of the translated coordinate. This supplies
arbitrarily many disjoint fibres for double-contact interpolation. -/

@[expose] public noncomputable section
open Polynomial DimensionGrowth.EtaleCompactSections
open scoped Polynomial
namespace DimensionGrowth.CurveInterpolation

variable {k : Type*} [Field k]
private def evaluationPrime (c : k) : PrimeSpectrum k[X] :=
  ⟨rationalParameterIdeal c,inferInstance⟩

private lemma evaluationPrime_injective : Function.Injective (evaluationPrime (k := k)) := by
  intro b c eq
  have same : rationalParameterIdeal b = rationalParameterIdeal c := congrArg PrimeSpectrum.asIdeal eq
  have mem : X - C b ∈ rationalParameterIdeal c := same ▸ Ideal.subset_span (Set.mem_singleton _)
  rw [rationalParameterIdeal,← Polynomial.ker_evalRingHom] at mem
  have vanish := RingHom.mem_ker.mp mem
  symm
  exact sub_eq_zero.mp (by simpa using vanish)

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
variable (A : Type*) [CommRing A] [IsDedekindDomain A] [Algebra k[X] A]
  [Module.IsTorsionFree k[X] A] [Module.Finite k[X] A]
  [Algebra.IsSeparable (FractionRing k[X]) (FractionRing A)]

/-- Every point in a scalar fibre outside one finite exceptional set has
local order one for the equation `X - c`. The assertion applies to every
prime over the fibre, including every branch of the chart. -/
theorem cofinite_simple_parameter_fibres :
    ∃ bad : Finset k, ∀ c ∉ bad, ∀ q : (rationalParameterIdeal c).primesOver A,
      (Ring.ord (Localization.AtPrime q.val)
        (algebraMap k[X] (Localization.AtPrime q.val) (X - C c))).toNat = 1 := by
  classical
  let π := PrimeSpectrum.comap (algebraMap k[X] A)
  have finite := (Algebra.finite_compl_unramifiedLocus k[X] A).image π
  let bad := (finite.preimage (f := evaluationPrime) evaluationPrime_injective.injOn).toFinset
  refine ⟨bad,fun c outside q ↦ ?_⟩
  let Q : PrimeSpectrum A := ⟨q.val,inferInstance⟩
  have lies : π Q = evaluationPrime c := PrimeSpectrum.ext (q.val.over_def (rationalParameterIdeal c)).symm
  have unramified : Q ∈ Algebra.unramifiedLocus k[X] A := by
    by_contra fails
    apply outside
    simpa only [bad,Set.Finite.mem_toFinset,Set.mem_preimage] using (show evaluationPrime c ∈ π '' (Algebra.unramifiedLocus k[X] A)ᶜ from ⟨Q,fails,lies⟩)
  have : Algebra.IsUnramifiedAt k[X] q.val := unramified
  rw [← finiteFibre_ramificationIdx_eq_ord A _ (show rationalParameterIdeal c = _ from rfl)]
  exact q.val.ramificationIdx_eq_one k[X]

/-- Over an infinite field the number of disjoint, entirely simple fibres
can be prescribed arbitrarily. -/
theorem exists_simple_parameter_fibres [Infinite k] (n : ℕ) :
    ∃ s : Finset k, s.card = n ∧ ∀ c ∈ s, ∀ q : (rationalParameterIdeal c).primesOver A,
      (Ring.ord (Localization.AtPrime q.val)
        (algebraMap k[X] (Localization.AtPrime q.val) (X - C c))).toNat = 1 := by
  obtain ⟨bad,good⟩ := cofinite_simple_parameter_fibres (k := k) A
  obtain ⟨s,off,card⟩ := bad.finite_toSet.infinite_compl.exists_subset_card_eq n
  exact ⟨s,card,fun c hc ↦ good c (off hc)⟩

/-- On a finite separable Dedekind chart one can simultaneously choose
arbitrarily many reduced parameter fibres, one more reduced fibre, and
global interpolating numerators. The denominator has a square factor on
the first fibres and a simple factor on the additional fibre. -/
theorem exists_doubleContact_interpolation_fibres_away [Infinite k] [Algebra k A]
    {F Γ ν : Type*} [Field F] [Algebra k F] [LinearOrderedCommGroupWithZero Γ]
    [MulArchimedean Γ] [Finite ν] (e : A →+* F) (t : F)
    (base : ∀ g : k[X], e (algebraMap k[X] A g) = g.aeval t)
    (v : ν → Valuation F Γ) [∀ j, (v j).IsTrivialOn k] (pole : ∀ j, 1 < v j t) (n : ℕ) (excluded : Finset k) :
    ∃ (s : Finset k) (c : k), c ∉ s ∧ n ≤ s.card ∧
      (∀ a, a = c ∨ a ∈ s → a ∉ excluded) ∧
      (∀ a, a = c ∨ a ∈ s → ∀ q : (rationalParameterIdeal a).primesOver A,
        (Ring.ord (Localization.AtPrime q.val)
          (algebraMap k[X] (Localization.AtPrime q.val) (X - C a))).toNat = 1) ∧
      let h := s.prod (fun a ↦ X - C a)
      let H := (X - C c) * h
      ∀ {κ : Type*} [Finite κ] (x : κ → A →ₐ[k] k), Function.Injective x →
        (∀ i, x i (algebraMap k[X] A H) = 0) → ∀ values : κ → k,
        ∃ r : A, (∀ i, x i r = values i) ∧ ∀ j, v j (e r / (H.aeval t * h.aeval t)) ≤ 1 := by
  classical
  obtain ⟨bad,good⟩ := cofinite_simple_parameter_fibres (k := k) A
  obtain ⟨N,interp⟩ := exists_interpolating_numerator (Module.Free.chooseBasis k[X] A) e t base v pole
  let avoid := bad ∪ excluded
  obtain ⟨s,off,card⟩ := avoid.finite_toSet.infinite_compl.exists_subset_card_eq (max n N)
  obtain ⟨c,hc⟩ := (s ∪ avoid).exists_notMem
  simp only [Finset.mem_union,not_or] at hc
  have outside {a : k} (ha : a = c ∨ a ∈ s) : a ∉ avoid :=
    ha.elim (fun h ↦ h ▸ hc.2) (fun hs ↦ off hs)
  refine ⟨s,c,hc.1,card.symm ▸ le_max_left _ _,fun a ha h ↦ outside ha (Finset.mem_union_right _ h),
    fun a ha ↦ good a (fun h ↦ outside ha (Finset.mem_union_left _ h)),?_⟩
  let h := s.prod (fun a ↦ X - C a)
  have monic : h.Monic := monic_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
  have deg : h.natDegree = s.card := by
    rw [show h.natDegree = _ from natDegree_prod_of_monic _ _ (fun a _ ↦ monic_X_sub_C a)]
    simp
  dsimp only
  intro κ _ x distinct kills vals
  exact interp ((X - C c) * h) h ((monic_X_sub_C c).mul monic) monic
    (by rw [deg,card]; exact le_max_right _ _) x distinct kills vals

/-- On a finite separable Dedekind chart one can simultaneously choose
arbitrarily many reduced parameter fibres, one more reduced fibre, and
global interpolating numerators. The denominator has a square factor on
the first fibres and a simple factor on the additional fibre. -/
theorem exists_doubleContact_interpolation_fibres [Infinite k] [Algebra k A]
    {F Γ ν : Type*} [Field F] [Algebra k F] [LinearOrderedCommGroupWithZero Γ]
    [MulArchimedean Γ] [Finite ν] (e : A →+* F) (t : F)
    (base : ∀ g : k[X], e (algebraMap k[X] A g) = g.aeval t)
    (v : ν → Valuation F Γ) [∀ j, (v j).IsTrivialOn k] (pole : ∀ j, 1 < v j t) (n : ℕ) :
    ∃ (s : Finset k) (c : k), c ∉ s ∧ n ≤ s.card ∧
      (∀ a, a = c ∨ a ∈ s → ∀ q : (rationalParameterIdeal a).primesOver A,
        (Ring.ord (Localization.AtPrime q.val)
          (algebraMap k[X] (Localization.AtPrime q.val) (X - C a))).toNat = 1) ∧
      let h := s.prod (fun a ↦ X - C a)
      let H := (X - C c) * h
      ∀ {κ : Type*} [Finite κ] (x : κ → A →ₐ[k] k), Function.Injective x →
        (∀ i, x i (algebraMap k[X] A H) = 0) → ∀ values : κ → k,
        ∃ r : A, (∀ i, x i r = values i) ∧ ∀ j, v j (e r / (H.aeval t * h.aeval t)) ≤ 1 := by
  obtain ⟨s,c,hc,card,-,simple,interp⟩ := exists_doubleContact_interpolation_fibres_away A e t base v pole n ∅
  exact ⟨s,c,hc,card,simple,interp⟩

end DimensionGrowth.CurveInterpolation
