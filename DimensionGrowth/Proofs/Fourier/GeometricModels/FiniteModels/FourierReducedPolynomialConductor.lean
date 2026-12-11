/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPolynomialConductor
import Mathlib.Algebra.Polynomial.EraseLead

/-! Absolute Swan conductors after reduction of an arbitrary polynomial phase. -/
public noncomputable section
open Polynomial
open scoped WithZero
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity ArtinSchreierTwist
/-- Eliminate leading pole orders divisible by the characteristic, up to an
Artin–Schreier coboundary. The remaining pole order cannot increase. -/
theorem polynomialReducedPole {K : Type} [Field K] [IsAlgClosed K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (P : Polynomial K) :
    ∃ R B : Polynomial K, P = R + (B^p-B) ∧ R.natDegree ≤ P.natDegree ∧
      (R.natDegree = 0 ∨ p.Coprime R.natDegree) := by
  classical
  by_cases reduce : P.natDegree ≠ 0 ∧ p ∣ P.natDegree
  · obtain ⟨t, ht⟩ := reduce.2
    have htpos : 0 < t := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ht; exact reduce.1 ht
    have smaller : t < P.natDegree := by
      rw [ht, Nat.mul_comm]
      exact lt_mul_of_one_lt_right htpos (Fact.out : p.Prime).one_lt
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq P.leadingCoeff (Fact.out : p.Prime).pos
    let b := monomial t a
    have power : b^p = monomial P.natDegree P.leadingCoeff := by
      rw [show b^p = _ from monomial_pow t a p, Nat.mul_comm, ← ht, ha]
    have lower : (P.eraseLead+b).natDegree < P.natDegree := by
      apply (natDegree_add_le ..).trans_lt
      apply max_lt
      · rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero P with h|h
        · exact h
        · simpa [h] using Nat.pos_of_ne_zero reduce.1
      · exact (natDegree_monomial_le a).trans_lt smaller
    obtain ⟨R, B, eq, bound, final⟩ := polynomialReducedPole (p := p) (P.eraseLead + b)
    refine ⟨R, B+b, ?_, bound.trans lower.le, final⟩
    rw [add_pow_char, power]
    linear_combination (eraseLead_add_monomial_natDegree_leadingCoeff P).symm + eq
  · refine ⟨P, 0, by simp [(Fact.out : p.Prime).ne_zero], le_rfl, ?_⟩
    by_cases h : P.natDegree = 0
    · exact Or.inl h
    · exact Or.inr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hd ↦ reduce ⟨h,hd⟩)
termination_by P.natDegree
/-- Translating a geometric Artin–Schreier root by a rational function
preserves its character, including the geometric Frobenius convention. -/
theorem primeCharacter_shift {p : ℕ} [Fact p.Prime]
    {F Ω S : Type} [Field F] [CharP F p] [Field Ω] [Algebra F Ω] [Field S]
    [Algebra (ZMod p) F] [Algebra (ZMod p) Ω] [IsScalarTower (ZMod p) F Ω]
    (θ : AddChar (ZMod p) S) {y : Ω} {u r : F}
    (hy : y^p-y = algebraMap F Ω u) (b : F)
    (hr : (y-algebraMap F Ω b)^Fintype.card (ZMod p) - (y-algebraMap F Ω b) = algebraMap F Ω r) :
    primeCharacter θ hy = character θ hr := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have tr : TauCeti.ArtinSchreier.translationHom hy = translation hr := by
    apply MonoidHom.ext
    intro g
    apply Multiplicative.toAdd.injective
    apply (algebraMap (ZMod p) Ω).injective
    have e := TauCeti.ArtinSchreier.aut_apply_eq_add_translationHom hy g
    have castEq : algebraMap (ZMod p) Ω = ZMod.castHom dvd_rfl Ω := RingHom.ext_zmod ..
    rw [translation_spec, map_sub, g.commutes, castEq]
    change (ZMod.cast _ : Ω) = _
    linear_combination -e
  rw [primeCharacter, character, tr]

open KloostermanPolynomialCover
/-- For an arbitrary phase and a nontrivial character of the given finite
field, a single prime-field phase computes the same geometric character.
Its pole order is zero or prime to the characteristic. -/
theorem polynomialReducedCharacter {S k K : Type} [Field S] [Field k] [Fintype k]
    [Field K] [IsAlgClosed K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP k p]
    [Algebra (ZMod p) k] [CharP K p] [Algebra (ZMod p) K]
    (ψ : AddChar k S) (nt : ψ ≠ 1) (P : Polynomial K) {z : GenericPoint K}
    (root : z^Fintype.card k-z = algebraMap (RatFunc K) (GenericPoint K) (value P)) :
    ∃ (θ : AddChar (ZMod p) S) (R : Polynomial K) (y : GenericPoint K)
      (hr : y^Fintype.card (ZMod p)-y = algebraMap (RatFunc K) (GenericPoint K) (value R)),
      θ ≠ 1 ∧ R.natDegree ≤ P.natDegree ∧ (R.natDegree = 0 ∨ p.Coprime R.natDegree) ∧
      character ψ root = character θ hr := by
  let F := RatFunc K
  let Ω := GenericPoint K
  obtain ⟨θ,h,ntθ,nh,phase⟩ := finiteField_trace_factor (p := p) ψ nt
  let c := algebraMap k K h
  obtain ⟨R,B,rep,deg,red⟩ := polynomialReducedPole (p := p) (Polynomial.C c * P)
  have ueq : algebraMap k F h * value P = value R + (value B^p - value B) := by
    have hrep := congrArg (algebraMap K[X] (RatFunc K)) rep
    simpa only [value, map_mul, map_add, map_sub, map_pow, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, c, ← IsScalarTower.algebraMap_apply] using hrep
  let y := traceRoot p h z
  let b := value B
  have hy : y^p-y = algebraMap F Ω (algebraMap k F h * value P) := traceRoot_equation h root
  have hr : (y-algebraMap F Ω b)^Fintype.card (ZMod p) - (y-algebraMap F Ω b) = algebraMap F Ω (value R) := by
    rw [ZMod.card, sub_pow_char]
    rw [ueq, map_add, map_sub, map_pow] at hy
    linear_combination hy
  refine ⟨θ, R, _, hr, ntθ, ?_, red, ?_⟩
  · simpa only [natDegree_C_mul (show c ≠ 0 from (map_ne_zero (algebraMap k K)).mpr nh)] using deg
  · exact (character_traceRoot_of_factor ψ θ h phase root).trans (primeCharacter_shift θ hy b hr)

/-- The absolute conductor for every polynomial phase is a single integer
bounded by its degree, uniformly for all prolongations at infinity. -/
theorem polynomialCharacterSwan_reducedDegree {S k K : Type} [Field S] [Field k] [Fintype k]
    [Field K] [IsAlgClosed K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP k p]
    [Algebra (ZMod p) k] (ψ : AddChar k S) (nt : ψ ≠ 1) (P : Polynomial K) {z : GenericPoint K}
    (root : z^Fintype.card k-z = algebraMap (RatFunc K) (GenericPoint K) (value P)) :
    ∃ m ≤ P.natDegree, (m = 0 ∨ p.Coprime m) ∧ ∀ O : ValuationSubring (GenericPoint K),
      O.comap (algebraMap (RatFunc K) (GenericPoint K)) = (infinity K).valuationSubring →
        coefficientSwan O (characterLine (character ψ root)) = m := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  let : Algebra (ZMod p) K := ZMod.algebra _ _
  obtain ⟨θ,R,y,hr,ntθ,deg,red,eq⟩ := polynomialReducedCharacter ψ nt P root
  refine ⟨R.natDegree, deg, red, ?_⟩
  intro O above
  rw [eq]
  by_cases zero : R.natDegree = 0
  · rw [polynomial_constant_character θ R zero hr, zero, Nat.cast_zero]
    exact characterSwan_zero_of_unramified O 1 (by simp)
  · exact polynomialCharacterSwan_eq_degree θ ntθ R (Nat.pos_of_ne_zero zero) (red.resolve_left zero) hr O above

open FixedSquareEllipticOpen
/-- The sum at any finite set of geometric punctures, with no restriction
on the degree of the polynomial or on the choice of additive character. -/
theorem polynomialCharacterSwan_sum_le {S k K : Type} [Field S] [Field k] [Fintype k]
    [Field K] [IsAlgClosed K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP k p]
    [Algebra (ZMod p) k] (ψ : AddChar k S) (P : Polynomial K) {z : GenericPoint K}
    (root : z^Fintype.card k-z = algebraMap (RatFunc K) (GenericPoint K) (value P))
    (T : Finset (Point K 2)) (O : T → ValuationSubring (GenericPoint K)) (above : ∀ x : T,
      (O x).comap (algebraMap (RatFunc K) (GenericPoint K)) = (parameterPlace x.val).valuationSubring) :
    ∑ x : T, coefficientSwan (O x) (characterLine (character ψ root)) ≤ P.natDegree := by
  classical
  by_cases nt : ψ = 1
  · have eq : character ψ root = 1 := by subst ψ; ext g; simp [character]
    rw [eq]
    rw [Finset.sum_eq_zero fun x _ ↦ characterSwan_zero_of_unramified (S := S) (O x) 1 (by simp)]
    exact bot_le
  have regular (x : T) (hx : x.val ≠ kloostermanInfinity K) :
      coefficientSwan (O x) (characterLine (character ψ root)) = 0 :=
    polynomialCharacterSwan_eq_zero_at_finite ψ P root _ (fun h ↦ hx ((parameterPlace_isInfinity _).mp h)) _ (above x)
  by_cases pole : kloostermanInfinity K ∈ T
  · let x : T := ⟨_,pole⟩
    rw [Finset.sum_eq_single x (fun y _ ne ↦ regular y (fun h ↦ ne (Subtype.ext h))) (by simp)]
    obtain ⟨m,le,_,value⟩ := polynomialCharacterSwan_reducedDegree ψ nt P root
    rw [value (O x) (by simpa only [x, parameterPlace_atInfinity] using above x)]
    exact_mod_cast le
  · rw [Finset.sum_eq_zero fun x _ ↦ regular x (fun h ↦ pole (h ▸ x.property))]
    exact bot_le

end DimensionGrowth.Fourier
