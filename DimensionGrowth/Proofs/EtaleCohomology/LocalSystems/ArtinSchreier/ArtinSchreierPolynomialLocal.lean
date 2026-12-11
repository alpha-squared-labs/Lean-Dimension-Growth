/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierFiniteCharacterSwan
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierUpperGroups

/-! Local action of the character of the original finite-field torsor on the
polynomial line. The valuation on its geometric generic field can have
nondiscrete value group. Only the cyclic quotient at a pole is normalized. -/

@[expose] public noncomputable section
open Polynomial
open scoped Classical WithZero IntermediateField

namespace DimensionGrowth.ArtinSchreierTwist

variable {k F Ω C Γ : Type*} [Field k] [Fintype k] [Field F] [Field Ω] [Field C]
  [Algebra k F] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω]
  [LinearOrderedCommGroupWithZero Γ]

/-- At every integral parameter the full residue-field inertia fixes the
translation coordinate, so the original character is unramified. -/
theorem inertia_le_character_ker (ψ : AddChar k C) {z : Ω} {r : F}
    (root : z ^ Fintype.card k - z = algebraMap F Ω r) (w : Valuation Ω Γ)
    (regular : w (algebraMap F Ω r) ≤ 1) :
    (w.valuationSubring.inertiaSubgroup F).map (w.valuationSubring.decompositionSubgroup F).subtype ≤
      (character ψ root).ker := by
  have integral : w z ≤ 1 := by
    by_contra! big
    have growth : w z < w (z ^ Fintype.card k) := by
      rw [map_pow]
      exact lt_self_pow₀ big Fintype.one_lt_card
    rw [← root, w.map_sub_eq_of_lt_left growth] at regular
    exact (big.trans growth).not_ge regular
  rintro _ ⟨g, hg, rfl⟩
  let x : w.valuationSubring := ⟨z, integral⟩
  have fixed : ∀ u : w.valuationSubring,
      IsLocalRing.residue w.valuationSubring (g • u) = IsLocalRing.residue w.valuationSubring u := by
    simpa [ValuationSubring.inertiaSubgroup, RingEquiv.ext_iff,
      IsLocalRing.residue_surjective.forall] using hg
  have difference : g • x - x ∈ IsLocalRing.maximalIdeal w.valuationSubring := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, fixed, sub_self]
  have small : w ((g : Gal(Ω/F)) z - z) < 1 := w.mem_maximalIdeal_iff.mp difference
  have zero : (translation root (g : Gal(Ω/F))).toAdd = 0 := by
    by_contra ne
    have unit : w (algebraMap k Ω ((translation root (g : Gal(Ω/F))).toAdd)) = 1 :=
      Valuation.IsTrivialOn.eq_one _ ne
    rw [translation_spec] at unit
    exact small.ne unit
  have one : translation root (g : Gal(Ω/F)) = 1 := Multiplicative.toAdd.injective zero
  change character ψ root (g : Gal(Ω/F)) = 1
  simp [character, one]

/-- If a point of the torsor is already rational, every choice of geometric
point gives the trivial generic character. -/
theorem character_eq_one_of_base_root (ψ : AddChar k C) {z : Ω} {r : F}
    (root : z ^ Fintype.card k - z = algebraMap F Ω r) {a : F} (rational : a ^ Fintype.card k - a = r) :
    character ψ root = 1 := by
  have other : (algebraMap F Ω a) ^ Fintype.card k - algebraMap F Ω a = algebraMap F Ω r := by
    rw [← map_pow, ← map_sub, rational]
  have trivial : translation other = 1 := by
    apply MonoidHom.ext
    intro g
    apply Multiplicative.toAdd.injective
    apply (algebraMap k Ω).injective
    change algebraMap k Ω ((translation other g).toAdd) = algebraMap k Ω 0
    rw [translation_spec, g.commutes, sub_self, map_zero]
  apply MonoidHom.ext
  intro g
  simp [character, translation_independent root other, trivial]

open KloostermanPolynomialCover
variable {K : Type} [Field K] [Algebra k K] [Algebra (RatFunc K) Ω] [IsScalarTower k (RatFunc K) Ω]

/-- All finite places of the polynomial line, including repeated geometric
zeros of the Kloosterman parameter. No condition on the order of the zero
or the degree of the twist is needed. -/
theorem polynomial_finite_inertia (ψ : AddChar k C) (R : K[X]) {z : Ω}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) Ω (value R))
    (v : Valuation (RatFunc K) ℤᵐ⁰) [v.IsTrivialOn K] (finite : ¬ v.IsEquiv (infinity K))
    (w : Valuation Ω Γ) (above : (w.comap (algebraMap (RatFunc K) Ω)).IsEquiv v) :
    (w.valuationSubring.inertiaSubgroup (RatFunc K)).map
      (w.valuationSubring.decompositionSubgroup (RatFunc K)).subtype ≤ (character ψ root).ker := by
  apply inertia_le_character_ker
  exact (Valuation.isEquiv_iff_val_le_one.mp above).mpr (polynomial_regular_away_infinity v finite R)

/-- This includes the zero polynomial. Over separably closed constants the
constant twist is geometrically trivial at every place, including infinity. -/
theorem polynomial_constant_character [IsSepClosed K] (ψ : AddChar k C) (R : K[X])
    (constant : R.natDegree = 0) {z : Ω}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) Ω (value R)) :
    character ψ root = 1 := by
  obtain ⟨b, hb⟩ := exists_root k K (R.coeff 0)
  apply character_eq_one_of_base_root ψ root (a := algebraMap K (RatFunc K) b)
  rw [← map_pow, ← map_sub, hb, eq_C_of_natDegree_eq_zero constant]
  simp only [coeff_C_zero, value]
  exact IsScalarTower.algebraMap_apply K K[X] (RatFunc K) _

end DimensionGrowth.ArtinSchreierTwist

namespace DimensionGrowth.ArtinSchreierInfinity

open KloostermanPolynomialCover
variable {k K Ω : Type} [Field k] [Fintype k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω]
  [Algebra (RatFunc K) Ω] [IsScalarTower k (RatFunc K) Ω] [Normal (RatFunc K) Ω]

/-- The actual finite-field character on the geometric generic point
factors through a totally ramified cyclic quotient of degree p at infinity.
Its upper break and stabilized wild conductor equal the polynomial degree.
The constants K can be the algebraic closure of the residue field k. -/
theorem polynomial_character_pole {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
    {C : Type*} [Field C] (ψ : AddChar k C) (non : ψ ≠ 1) (R : K[X]) (pos : 0 < R.natDegree)
    (cop : p.Coprime R.natDegree) {z : Ω}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) Ω (value R)) :
    ∃ (L : IntermediateField (RatFunc K) Ω) (normal : Normal (RatFunc K) L)
      (χ : Gal(L/(RatFunc K)) →* Cˣ), χ ≠ 1 ∧ Function.Surjective (restriction L normal) ∧
        ArtinSchreierTwist.character ψ root = χ.comp (restriction L normal) ∧
        Module.finrank (RatFunc K) L = p ∧
        ∃ w : Valuation L ℤᵐ⁰, Function.Surjective w ∧
          (w.comap (algebraMap (RatFunc K) L)).IsEquiv (infinity K) ∧ restrictionIndex (RatFunc K) w = p ∧
          (∀ u : ℝ, upperGroup (RatFunc K) w u = if u ≤ R.natDegree then ⊤ else ⊥) ∧
          ∀ N ≥ R.natDegree, wildConductorSum (RatFunc K) w N χ = R.natDegree := by
  obtain ⟨θ, h, nonθ, nh, factor⟩ := finiteField_trace_factor (p := p) ψ non
  obtain ⟨normal, χ, nonχ, onto, pullback, w, nw, above, dim, index, groups, conductor⟩ :=
    traceCharacter_pole ψ θ nonθ h nh factor root (infinity K) infinity_surjective pos cop (infinity_polynomial_ord R)
  have finite := Module.finite_of_finrank_pos (dim.symm ▸ (Fact.out : p.Prime).pos)
  exact ⟨_, normal, χ, nonχ, onto, pullback, dim, w, nw, above, index,
    upperGroups_of_lowerGroups w groups, conductor⟩

end DimensionGrowth.ArtinSchreierInfinity
