/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import TauCeti.FieldTheory.ArtinSchreier.Basic
public import TauCeti.RingTheory.Valuation.Discrete.PowerSubSelf
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.Tactic

/-! Function-field input to the constant-phase argument in `Claim.topDegreeTwists` and
`Claim.fourierSupport`. A small pole keeps each nonzero scalar twist geometrically nontrivial,
including after passing to a quadratic Kummer cover. -/

public section
open scoped WithZero
open Module Polynomial
namespace DimensionGrowth

/-- At any discrete valuation trivial on the constant field, the affine
changes of a phase allowed by an additive character preserve a pole and its order. -/
theorem fourierPhase_affinePoleOrder {k F : Type*} [Field k] [Field F] [Algebra k F]
    (v : Valuation F ℤᵐ⁰) [trivialOn : v.IsTrivialOn k] {f : F} (pole : v.ord f < 0)
    {a : k} (ha : a ≠ 0) (c : k) :
    v.ord (algebraMap k F a*f+algebraMap k F c) = v.ord f := by
  have nz := v.valuation_ne_zero_of_ord_ne_zero pole.ne
  have va := trivialOn.eq_one a ha
  have product : v.ord (algebraMap k F a*f) = v.ord f := by
    rw [v.ord_mul (va.trans_ne one_ne_zero) nz,Valuation.ord_def v (algebraMap k F a),va]
    simp
  by_cases hc : c=0
  · simpa [hc] using product
  have vc := trivialOn.eq_one c hc
  have constant : v.ord (algebraMap k F c) = 0 := by simp [Valuation.ord_def,vc]
  have less : v.ord (algebraMap k F a*f) < v.ord (algebraMap k F c) := by rwa [product,constant]
  rw [v.ord_add_eq_min_of_ord_ne (v.valuation_ne_zero_of_ord_ne_zero (product ▸ pole.ne))
    (vc.trans_ne one_ne_zero) less.ne,min_eq_left less.le,product]

/-- If the curve phase has one pole of order strictly between 0 and p,
the Artin–Schreier cover for every nonzero scalar multiple and every
constant shift is integral at the generic point. -/
theorem fourierPhase_smallPole_irreducible {k F : Type*} [Field k] [Field F] [Algebra k F]
    (v : Valuation F ℤᵐ⁰) [v.IsTrivialOn k] {p m : ℕ} [Fact p.Prime] [CharP F p]
    {f : F} (ord : v.ord f = -(m:ℤ)) (pos : 0<m) (small : m<p) {a : k} (ha : a≠0) (c : k) :
    Irreducible (X^p-X-C (algebraMap k F a*f+algebraMap k F c) : Polynomial F) := by
  have negative : v.ord f < 0 := by omega
  have order := (fourierPhase_affinePoleOrder v negative ha c).trans ord
  have notDvd : ¬(p:ℤ) ∣ v.ord (algebraMap k F a*f+algebraMap k F c) := by
    rw [order,dvd_neg,Int.natCast_dvd_natCast]
    exact Nat.not_dvd_of_pos_of_lt pos small
  apply TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C
  intro w
  exact (v.ne_pow_sub_self_of_ord_neg_of_not_dvd (Fact.out : p.Prime).one_lt
    (by rw [order]; omega) notDvd w).symm

/-- An integral Artin–Schreier cover stays integral after any finite
extension of the function field whose degree is prime to p. A root would
split the polynomial, so its degree would divide the extension degree. -/
theorem fourierPhase_primeToDegree {F E : Type*} [Field F] [Field E] [Algebra F E]
    {p : ℕ} [Fact p.Prime] [CharP F p] {u : F} (irr : Irreducible (X^p-X-C u : Polynomial F))
    (noDiv : ¬p ∣ finrank F E) :
    Irreducible (X^p-X-C (algebraMap F E u) : Polynomial E) := by
  let : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  apply TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C
  intro y root
  have split := TauCeti.ArtinSchreier.splits root
  have divides := Polynomial.Irreducible.natDegree_dvd_finrank irr split
  rw [natDegree_sub_C,natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt] at divides
  exact noDiv divides

/-- In odd characteristic this applies on every generic component of
the quadratic Kummer cover, including components of degree one. -/
theorem fourierPhase_smallPole_quadraticCover {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra F E] [FiniteDimensional F E] (degree : finrank F E ≤ 2)
    (v : Valuation F ℤᵐ⁰) [v.IsTrivialOn k] {p m : ℕ} [Fact p.Prime] [CharP F p] (odd : 2<p)
    {f : F} (ord : v.ord f = -(m:ℤ)) (pos : 0<m) (small : m<p) {a : k} (ha : a≠0) (c : k) :
    Irreducible (X^p-X-C (algebraMap F E (algebraMap k F a*f+algebraMap k F c)) : Polynomial E) :=
  fourierPhase_primeToDegree (fourierPhase_smallPole_irreducible v ord pos small ha c)
    (Nat.not_dvd_of_pos_of_lt Module.finrank_pos (degree.trans_lt odd))

end DimensionGrowth
