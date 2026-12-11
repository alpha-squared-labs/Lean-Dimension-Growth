/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierLowerGroups
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankOneTwistConductor

/-! The rank-one Swan conductor of the polynomial Artin–Schreier
character at infinity, computed on its explicit cyclic cover. -/

@[expose] public noncomputable section
open scoped WithZero Classical IntermediateField
open Module Finset Polynomial

namespace DimensionGrowth.ArtinSchreierInfinity

variable {G C : Type*} [Group G] [Field C]

def characterLine (χ : G →* Cˣ) : Representation C G C :=
  (Algebra.lsmul C C C : C →ₐ[C] Module.End C C).toMonoidHom.comp ((Units.coeHom C).comp χ)

private theorem fullGroup_codim (χ : G →* Cˣ) (non : χ ≠ 1) :
    inertiaFixedCodim (characterLine χ) ⊤ = 1 := by
  obtain ⟨g, hg⟩ : ∃ g, χ g ≠ 1 := by
    by_contra! all
    exact non (MonoidHom.ext all)
  have fixed : Representation.invariants ((characterLine χ).comp (⊤ : Subgroup G).subtype) = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    change x = 0
    by_contra nx
    have eq : (χ g : C) * x = x := hx ⟨g, Subgroup.mem_top _⟩
    exact hg (Units.ext (mul_right_cancel₀ nx (eq.trans (one_mul x).symm)))
  rw [inertiaFixedCodim, fixed, finrank_bot C C, CommSemiring.finrank_self, Nat.sub_zero]

private theorem trivialGroup_codim (χ : G →* Cˣ) : inertiaFixedCodim (characterLine χ) ⊥ = 0 := by
  have fixed : Representation.invariants ((characterLine χ).comp (⊥ : Subgroup G).subtype) = ⊤ := by
    apply top_unique
    intro x _ g
    change (χ (g : G) : C) * x = x
    rw [show (g : G) = 1 from g.property, map_one, Units.val_one, one_mul]
  rw [inertiaFixedCodim, fixed, finrank_top, Nat.sub_self]

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The usual lower-numbering sum of fixed-space codimensions with weights
1/[G₀:Gᵢ], for a totally ramified cover and indices 1,…,n. -/
def wildConductorSum (F : Type*) [Field F] [Algebra F E] (w : Valuation E ℤᵐ⁰)
    (n : ℕ) (χ : Gal(E/F) →* Cˣ) : ℚ :=
  inertiaConductorSum (range n) (fun j ↦ lowerGroup F w (j + 1))
    (fun j ↦ ((lowerGroup F w (j + 1)).index : ℚ)⁻¹) (characterLine χ)

theorem character_swan_of_lowerGroups (w : Valuation E ℤᵐ⁰) {m : ℕ}
    (groups : ∀ i, lowerGroup F w i = if i ≤ m then ⊤ else ⊥)
    (χ : Gal(E/F) →* Cˣ) (non : χ ≠ 1) :
    wildConductorSum F w m χ = m := by
  unfold wildConductorSum inertiaConductorSum
  calc
    _ = ∑ _j ∈ range m, (1 : ℚ) := by
      apply sum_congr rfl
      intro j hj
      dsimp only
      rw [groups (j + 1), ite_eq_left (show j + 1 ≤ m from mem_range.mp hj), fullGroup_codim χ non]
      simp
    _ = (m : ℚ) := by simp

/-- All truncations beyond the last nontrivial group give the same
conductor. In particular no positive lower levels are discarded. -/
theorem stabilized_character_swan (w : Valuation E ℤᵐ⁰) {m : ℕ}
    (groups : ∀ i, lowerGroup F w i = if i ≤ m then ⊤ else ⊥)
    (χ : Gal(E/F) →* Cˣ) (non : χ ≠ 1) {N : ℕ} (hN : m ≤ N) :
    wildConductorSum F w N χ = m := by
  calc
    _ = wildConductorSum F w m χ := by
      apply (Finset.sum_subset (Finset.range_mono hN) ?_).symm
      intro j _ outside
      simp only [mem_range, not_lt] at outside
      dsimp only
      rw [groups (j + 1), ite_eq_right (by omega), trivialGroup_codim, Nat.cast_zero, mul_zero]
    _ = (m : ℚ) := character_swan_of_lowerGroups w groups χ non

variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- The inverse translation character, in the convention for geometric Frobenius. -/
def primeCharacter (ψ : AddChar (ZMod p) C) {y : E} {u : F}
    (root : y ^ p - y = algebraMap F E u) : Gal(E/F) →* Cˣ :=
  (ψ.toMonoidHom.toHomUnits.comp (TauCeti.ArtinSchreier.translationHom root))⁻¹

theorem primeCharacter_ne_one {y : E} {u : F}
    (root : y ^ p - y = algebraMap F E u) (gen : F⟮y⟯ = ⊤)
    (noRoot : ∀ t : F, t ^ p - t ≠ u) (ψ : AddChar (ZMod p) C) (non : ψ ≠ 1) :
    primeCharacter ψ root ≠ 1 := by
  let θ := TauCeti.ArtinSchreier.autEquivZmod root gen noRoot
  intro trivial
  apply non
  ext a
  let g := θ.symm (Multiplicative.ofAdd a)
  have translate : TauCeti.ArtinSchreier.translationHom root g = Multiplicative.ofAdd a := by
    calc
      _ = θ g := (TauCeti.ArtinSchreier.autEquivZmod_apply root gen _ g).symm
      _ = _ := θ.apply_symm_apply _
  have one := DFunLike.congr_fun trivial g
  change ((ψ.toMonoidHom.toHomUnits.comp (TauCeti.ArtinSchreier.translationHom root)) g)⁻¹ = 1 at one
  have eq := congrArg Units.val (inv_eq_one.mp one)
  simpa only [MonoidHom.comp_apply, MonoidHom.coe_toHomUnits, AddChar.toMonoidHom_apply,
    translate, toAdd_ofAdd, Units.val_one, one_apply] using eq

/-- The character supplied by a nontrivial additive character on the
prime field has conductor m on a reduced pole of order m. -/
theorem primeCharacter_swan (v : Valuation F ℤᵐ⁰) (w : Valuation E ℤᵐ⁰)
    (nv : Function.Surjective v) (nw : Function.Surjective w)
    (above : (w.comap (algebraMap F E)).IsEquiv v) {y : E} {u : F}
    (root : y ^ p - y = algebraMap F E u) (gen : F⟮y⟯ = ⊤)
    {m : ℕ} (pos : 0 < m) (cop : p.Coprime m) (pole : v.ord u = -(m : ℤ))
    (ψ : AddChar (ZMod p) C) (non : ψ ≠ 1) :
    wildConductorSum F w m (primeCharacter ψ root) = m := by
  apply character_swan_of_lowerGroups w (lowerGroups v w nv nw above root gen pos cop pole)
  have pp := (Fact.out : p.Prime)
  have nd : ¬ (p : ℤ) ∣ v.ord u := by
    rw [pole, dvd_neg, Int.natCast_dvd_natCast]
    exact pp.coprime_iff_not_dvd.mp cop
  exact primeCharacter_ne_one root gen (fun t ↦
    (v.ne_pow_sub_self_of_ord_neg_of_not_dvd pp.one_lt (by rw [pole]; omega) nd t).symm) ψ non

open KloostermanPolynomialCover

variable {k : Type} [Field k] [CharP k p]

/-- The particular cyclic function field is selected inside the same fixed
separable closure used for the generic-point pullbacks. The pole and the
valuation above it both exist, and every rank-one nontrivial character of
this cover has Swan conductor deg R. -/
theorem polynomial_swan (R : k[X]) (h : k) (nh : h ≠ 0) (pos : 0 < R.natDegree)
    (small : R.natDegree < p) :
    ∃ y : Closure k,
      y ^ p - y = algebraMap (RatFunc k) (Closure k) (value (Polynomial.C h * R)) ∧
      let E := (RatFunc k)⟮y⟯
      ∃ w : Valuation E ℤᵐ⁰, Function.Surjective w ∧
        (w.comap (algebraMap (RatFunc k) E)).IsEquiv (infinity k) ∧
        finrank (RatFunc k) E = p ∧ restrictionIndex (RatFunc k) w = p ∧
        (∀ i, lowerGroup (RatFunc k) w i = if i ≤ R.natDegree then ⊤ else ⊥) ∧
        ∀ (χ : Gal(E/(RatFunc k)) →* Cˣ), χ ≠ 1 →
          wildConductorSum (RatFunc k) w R.natDegree χ = R.natDegree := by
  let F := RatFunc k
  let u : F := value (Polynomial.C h * R)
  have pp := (Fact.out : p.Prime)
  have cop : p.Coprime R.natDegree := pp.coprime_iff_not_dvd.mpr
    (fun divides ↦ (Nat.not_le_of_lt small) (Nat.le_of_dvd pos divides))
  have pole : (infinity k).ord u = -(R.natDegree : ℤ) := by
    rw [show u = _ from rfl, infinity_polynomial_ord, natDegree_C_mul nh]
  have ch : (p : Closure k) = 0 := CharP.cast_eq_zero _ p
  obtain ⟨y, eq⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C
    (1 : Closure k) (-1) (-algebraMap F (Closure k) u) ch pp.one_lt (neg_ne_zero.mpr one_ne_zero)
  have hy : y ^ p - y = algebraMap F (Closure k) u := by linear_combination eq
  refine ⟨y, hy, ?_⟩
  let E := F⟮y⟯
  let ξ : E := IntermediateField.AdjoinSimple.gen F y
  have root : ξ ^ p - ξ = algebraMap F E u := Subtype.ext hy
  have gen : F⟮ξ⟯ = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.map_top,
      IntermediateField.fieldRange_val]
    rfl
  have split := TauCeti.ArtinSchreier.isSplittingField root gen
  have : FiniteDimensional F E := IsSplittingField.finiteDimensional E (X ^ p - X - Polynomial.C u)
  have : IsGalois F E := TauCeti.ArtinSchreier.isGalois root gen
  obtain ⟨w, nw, above⟩ := exists_normalized_extension (E := E) (infinity k) infinity_surjective
  obtain ⟨dim, index, _⟩ := pole_orders (infinity k) w infinity_surjective nw above root gen pos cop pole
  have groups := lowerGroups (infinity k) w infinity_surjective nw above root gen pos cop pole
  exact ⟨w, nw, above, dim, index, groups, character_swan_of_lowerGroups w groups⟩

end DimensionGrowth.ArtinSchreierInfinity
