/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.Tactic

/-! A principal ideal in a finite free algebra over a factorial
parameter ring is detected at its minimal primes if it contains a
nonzero parameter. For a proper pair of equations such a parameter
is supplied by their resultant in a monic coordinate. -/

public noncomputable section
open Module
namespace DimensionGrowth

/-- Ideal membership can be checked after localizing at each of the
minimal primes over the ideal. The multiplier clears a local denominator. -/
@[expose] def detectedAtMinimalPrimes {A : Type*} [CommRing A] (I : Ideal A) : Prop :=
  ∀ x : A, (∀ P ∈ I.minimalPrimes, ∃ s ∉ P, s*x ∈ I) → x ∈ I

theorem detectedAtMinimalPrimes.comap {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (onto : Function.Surjective f) {I : Ideal B} (h : detectedAtMinimalPrimes I) :
    detectedAtMinimalPrimes (I.comap f) := by
  intro x localMem
  apply h (f x)
  intro P minP
  obtain ⟨s,ns,prod⟩ := localMem (P.comap f) (Ideal.minimalPrimes_comap_of_surjective onto minP)
  exact ⟨f s,ns,(map_mul f s x) ▸ (show f (s*x) ∈ I from prod)⟩

/-- A locally simple minimal component contributes no nilpotents
once ideal membership is detected over the minimal components. -/
theorem detectedAtMinimalPrimes.isRadical {A : Type*} [CommRing A] {I : Ideal A}
    (h : detectedAtMinimalPrimes I)
    (simple : ∀ P ∈ I.minimalPrimes, ∀ x ∈ P, ∃ s ∉ P, s*x ∈ I) : I.IsRadical := by
  intro x hx
  exact h x fun P minP ↦ simple P minP x ((minP.isPrime.radical_le_iff.mpr minP.le) hx)

private theorem primeDivisor_of_denominator {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {d v : R} (nd : d ≠ 0) (bad : ¬ d ∣ v) :
    ∃ t : R, Prime t ∧ ∀ a : R, d ∣ a*v → t ∣ a := by
  obtain ⟨b,c,g,coprime,eqd,eqv⟩ := UniqueFactorizationMonoid.exists_reduced_factors d nd v
  have nonzero : g*b ≠ 0 := eqd.trans_ne nd
  have nb := right_ne_zero_of_mul nonzero
  have notUnit : ¬ IsUnit b := fun unit ↦ bad (eqd ▸ eqv ▸ mul_dvd_mul_left g unit.dvd)
  obtain ⟨t,irr,div⟩ := WfDvdMonoid.exists_irreducible_factor notUnit nb
  refine ⟨t,irr.prime,fun a h ↦ div.trans (coprime.dvd_of_dvd_mul_right ?_)⟩
  rw [←eqd,←eqv,mul_left_comm] at h
  exact (mul_dvd_mul_iff_left (left_ne_zero_of_mul nonzero)).mp h

private theorem prime_below_principal_eq {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] {t : R} (prime : Prime t) (P : Ideal R) [P.IsPrime]
    (small : P ≤ Ideal.span {t}) (nonzero : P ≠ ⊥) : P = Ideal.span {t} := by
  have : (Ideal.span {t}).IsPrime := (Ideal.span_singleton_prime prime.ne_zero).mpr prime
  by_contra ne
  have less := Ideal.height_strict_mono_of_isPrime_of_isPrime (lt_of_le_of_ne small ne)
  have height := Ideal.height_span_singleton_le_one prime.not_isUnit
  exact nonzero (Ideal.height_eq_zero_iff_eq_bot.mp (Order.lt_one_iff.mp (less.trans_le height)))

/-- If a principal ideal contains a nonzero base parameter, each nonzero
class survives at some minimal prime. The witness is a prime factor of
a denominator of a basis coordinate. The finite free algebra may itself
have nilpotents. -/
theorem finiteFreePrincipal_detected {R A : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [UniqueFactorizationMonoid R] [CommRing A]
    [Algebra R A] [Module.Finite R A] [Module.Free R A]
    (g : A) (d : R) (nd : d ≠ 0) (divides : g ∣ algebraMap R A d) :
    detectedAtMinimalPrimes (Ideal.span {g}) := by
  classical
  let I : Ideal A := Ideal.span {g}
  obtain ⟨c,scalar⟩ := divides
  let b := Module.Free.chooseBasis R A
  intro x localMem
  by_contra bad
  have miss : ¬ g ∣ x := fun h ↦ bad (Ideal.mem_span_singleton.mpr h)
  obtain ⟨i,den⟩ : ∃ i, ¬d ∣ b.repr (c*x) i := by
    by_contra! all
    choose v hv using all
    let y := ∑ j, v j • b j
    have equal : c*x = d • y := by
      rw [←b.sum_repr (c*x)]
      simp only [y,Finset.smul_sum,←mul_smul,hv]
    apply miss
    refine ⟨y,smul_right_injective A nd ?_⟩
    simp only [Algebra.smul_def]
    calc
      algebraMap R A d * x = g*(c*x) := by rw [scalar,mul_assoc]
      _ = algebraMap R A d * (g*y) := by rw [equal,Algebra.smul_def]; ring
  obtain ⟨t,pt,forces⟩ := primeDivisor_of_denominator nd den
  let basePrime : Ideal R := Ideal.span {t}
  let _ : basePrime.IsPrime := (Ideal.span_singleton_prime pt.ne_zero).mpr pt
  let J := I.colon {x}
  have bound : J.under R ≤ basePrime := by
    intro a ha
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp
      (show algebraMap R A a*x ∈ I from Submodule.mem_colon_singleton.mp ha)
    apply Ideal.mem_span_singleton.mpr (forces a ?_)
    have equality : a • (c*x) = d • u := by
      simp only [Algebra.smul_def]
      calc
        algebraMap R A a*(c*x) = c*(algebraMap R A a*x) := by ring
        _ = algebraMap R A d*u := by rw [hu,scalar]; ring
    refine ⟨b.repr u i,?_⟩
    simpa using congrArg (fun z ↦ b.repr z i) equality
  obtain ⟨P,jp,hP,con⟩ := Ideal.exists_ideal_comap_le_prime basePrime J bound
  have ip : I ≤ P := fun z hz ↦ jp (Submodule.mem_colon_singleton.mpr (I.mul_mem_right x hz))
  obtain ⟨Q,hQ,le⟩ := Ideal.exists_minimalPrimes_le ip
  let _ : Q.IsPrime := hQ.isPrime
  have qBase := prime_below_principal_eq pt (Q.under R) ((Ideal.comap_mono le).trans con) (by
    intro zero
    have inside : d ∈ Q.under R := hQ.le (Ideal.mem_span_singleton.mpr ⟨c,scalar⟩)
    exact nd (Ideal.mem_bot.mp (zero ▸ inside)))
  have eq : Q=P := le.antisymm (by
    by_contra no
    exact (Ideal.IsIntegral.under_lt_under (R:=R) (lt_of_le_not_ge le no)).not_ge (qBase ▸ con))
  obtain ⟨s,ns,kills⟩ := localMem P (eq ▸ hQ)
  exact ns (jp (Submodule.mem_colon_singleton.mpr kills))

end DimensionGrowth
