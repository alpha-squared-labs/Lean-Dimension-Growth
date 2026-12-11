/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierTraceDescent
public import TauCeti.NumberTheory.AddCharacter.Classification

/-! The Swan conductor of the original finite-field character. The cyclic
quotient of the q-element torsor is an actual subfield of the chosen normal
geometric coefficient field. -/

@[expose] public noncomputable section
open scoped WithZero Classical IntermediateField
open Module Polynomial

namespace DimensionGrowth.ArtinSchreierInfinity

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

/-- Restriction of automorphisms, with the normality proof of the chosen
cyclic subfield made explicit. -/
def restriction (L : IntermediateField F Ω) (normal : Normal F L) : Gal(Ω/F) →* Gal(L/F) :=
  AlgEquiv.restrictNormalHom L

theorem primeCharacter_restriction {p : ℕ} [Fact p.Prime] [CharP F p]
    {C : Type*} [Field C] (ψ : AddChar (ZMod p) C) (L : IntermediateField F Ω)
    (normal : Normal F L) (y : L) {u : F}
    (large : (y : Ω) ^ p - (y : Ω) = algebraMap F Ω u) (small : y ^ p - y = algebraMap F L u) :
    primeCharacter ψ large = (primeCharacter ψ small).comp (restriction L normal) := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  apply MonoidHom.ext
  intro g
  let σ := restriction L normal g
  have tr : (TauCeti.ArtinSchreier.translationHom large g).toAdd =
      (TauCeti.ArtinSchreier.translationHom small σ).toAdd := by
    apply (ZMod.castHom (m := p) dvd_rfl Ω).injective
    have cast (b : ZMod p) : algebraMap L Ω (ZMod.cast b : L) = (ZMod.cast b : Ω) :=
      DFunLike.congr_fun (RingHom.ext_zmod
        ((algebraMap L Ω).comp (ZMod.castHom dvd_rfl L)) (ZMod.castHom dvd_rfl Ω)) b
    have eq := congrArg (algebraMap L Ω) (TauCeti.ArtinSchreier.aut_apply_eq_add_translationHom small σ)
    rw [map_add, cast, show algebraMap L Ω (σ y) = g (y : Ω) from AlgEquiv.restrictNormalHom_apply L g y] at eq
    change (ZMod.cast _ : Ω) = ZMod.cast _
    exact add_left_cancel ((TauCeti.ArtinSchreier.aut_apply_eq_add_translationHom large g).symm.trans eq)
  rw [MonoidHom.comp_apply, primeCharacter, primeCharacter, MonoidHom.inv_apply, MonoidHom.inv_apply, inv_inj]
  apply Units.ext
  exact congrArg ψ tr

variable {k : Type*} [Field k] [Fintype k] [Algebra k F] [Algebra k Ω] [IsScalarTower k F Ω]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

/-- The cyclic quotient attached to a specified nontrivial character
of the prime field and trace parameter. All actions are over C. -/
theorem traceCharacter_pole {C : Type*} [Field C] [Normal F Ω] (ψ : AddChar k C)
    (θ : AddChar (ZMod p) C) (nonθ : θ ≠ 1) (h : k) (nh : h ≠ 0)
    (phase : ∀ a : k, ψ a = θ (Algebra.trace (ZMod p) k (h * a)))
    {r : F} {z : Ω} (root : z ^ Fintype.card k - z = algebraMap F Ω r)
    (v : Valuation F ℤᵐ⁰) (nv : Function.Surjective v)
    {m : ℕ} (pos : 0 < m) (cop : p.Coprime m) (pole : v.ord r = -(m : ℤ)) :
    let L := F⟮traceRoot p h z⟯
    ∃ (normal : Normal F L) (χ : Gal(L/F) →* Cˣ), χ ≠ 1 ∧
        Function.Surjective (restriction L normal) ∧
        ArtinSchreierTwist.character ψ root = χ.comp (restriction L normal) ∧
        ∃ w : Valuation L ℤᵐ⁰, Function.Surjective w ∧
          (w.comap (algebraMap F L)).IsEquiv v ∧ finrank F L = p ∧ restrictionIndex F w = p ∧
          (∀ i, lowerGroup F w i = if i ≤ m then ⊤ else ⊥) ∧
          ∀ N ≥ m, wildConductorSum F w N χ = m := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  let u := algebraMap k F h * r
  have nr : r ≠ 0 := fun zero ↦ by simp [zero] at pole; omega
  have hu : v.ord u = -(m : ℤ) := by
    rw [show u = _ from rfl, v.ord_mul (v.ne_zero_iff.mpr ((_root_.map_ne_zero _).mpr nh)) (v.ne_zero_iff.mpr nr)]
    have unit : v (algebraMap k F h) = 1 := Valuation.IsTrivialOn.eq_one h nh
    rw [Valuation.ord_def v (algebraMap k F h), unit, WithZero.log_one, neg_zero, zero_add, pole]
  let y := traceRoot p h z
  let L := F⟮y⟯
  let ξ : L := IntermediateField.AdjoinSimple.gen F y
  have large : y ^ p - y = algebraMap F Ω u := traceRoot_equation h root
  have small : ξ ^ p - ξ = algebraMap F L u := Subtype.ext large
  have gen : F⟮ξ⟯ = ⊤ := by
    apply IntermediateField.map_injective L.val
    rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.map_top,
      IntermediateField.fieldRange_val]
    rfl
  have split := TauCeti.ArtinSchreier.isSplittingField small gen
  have : FiniteDimensional F L := IsSplittingField.finiteDimensional L (X ^ p - X - Polynomial.C u)
  have gal := TauCeti.ArtinSchreier.isGalois small gen
  let normal : Normal F L := inferInstance
  let χ := primeCharacter θ small
  have nd : ¬ (p : ℤ) ∣ v.ord u := by
    rw [hu, dvd_neg, Int.natCast_dvd_natCast]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp cop
  have nonχ : χ ≠ 1 := primeCharacter_ne_one small gen
    (fun t ↦ (v.ne_pow_sub_self_of_ord_neg_of_not_dvd (Fact.out : p.Prime).one_lt
      (by rw [hu]; omega) nd t).symm) θ nonθ
  refine ⟨normal, χ, nonχ, AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := L) Ω, ?_, ?_⟩
  · exact (character_traceRoot_of_factor ψ θ h phase root).trans
      (primeCharacter_restriction θ L normal ξ large small)
  · obtain ⟨w, nw, above⟩ := exists_normalized_extension (E := L) v nv
    obtain ⟨rank, e, _⟩ := pole_orders v w nv nw above small gen pos cop hu
    have groups := lowerGroups v w nv nw above small gen pos cop hu
    exact ⟨w, nw, above, rank, e, groups, fun _ hN ↦ stabilized_character_swan w groups χ nonχ hN⟩

omit [CharP k p] in
/-- Every nontrivial character of k into a field has a prime-field
character and a nonzero trace parameter over that same coefficient field. -/
theorem finiteField_trace_factor {C : Type*} [Field C] (ψ : AddChar k C) (non : ψ ≠ 1) :
    ∃ (θ : AddChar (ZMod p) C) (h : k), θ ≠ 1 ∧ h ≠ 0 ∧
      ∀ a : k, ψ a = θ (Algebra.trace (ZMod p) k (h * a)) := by
  obtain ⟨b, nb⟩ : ∃ b, ψ b ≠ 1 := by
    by_contra! all
    exact non (DFunLike.ext _ _ fun x ↦ all x)
  let l := (AddMonoidHom.mulLeft b).comp (algebraMap (ZMod p) k).toAddMonoidHom
  let θ := ψ.compAddMonoidHom l
  have value : θ 1 = ψ b := by simp [θ, l]
  have nb' : θ 1 ≠ 1 := by rwa [value]
  have nonθ : θ ≠ 1 := fun eq ↦ nb (by simpa [value] using DFunLike.congr_fun eq 1)
  obtain ⟨h, eq, _⟩ := AddChar.existsUnique_apply_trace_mul θ
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr nb')) ψ
  refine ⟨θ, h, nonθ, ?_, fun a ↦ (eq a).symm⟩
  rintro rfl
  exact non (DFunLike.ext _ _ fun x ↦ by simpa using (eq x).symm)

/-- The conductor of a nontrivial complex character, with its normalized
prime-field character and explicit cyclic quotient. -/
theorem finiteCharacter_pole [Normal F Ω] (ψ : AddChar k ℂ) (non : ψ ≠ 1)
    {r : F} {z : Ω} (root : z ^ Fintype.card k - z = algebraMap F Ω r)
    (v : Valuation F ℤᵐ⁰) (nv : Function.Surjective v)
    {m : ℕ} (pos : 0 < m) (cop : p.Coprime m) (pole : v.ord r = -(m : ℤ)) :
    ∃ h : k, h ≠ 0 ∧ (∀ a : k, ψ a = ZMod.stdAddChar (Algebra.trace (ZMod p) k (h * a))) ∧
      let L := F⟮traceRoot p h z⟯
      ∃ (normal : Normal F L) (χ : Gal(L/F) →* ℂˣ), χ ≠ 1 ∧
        Function.Surjective (restriction L normal) ∧
        ArtinSchreierTwist.character ψ root = χ.comp (restriction L normal) ∧
        ∃ w : Valuation L ℤᵐ⁰, Function.Surjective w ∧
          (w.comap (algebraMap F L)).IsEquiv v ∧ finrank F L = p ∧ restrictionIndex F w = p ∧
          (∀ i, lowerGroup F w i = if i ≤ m then ⊤ else ⊥) ∧
          ∀ N ≥ m, wildConductorSum F w N χ = m := by
  obtain ⟨h, nh, phase⟩ := exists_trace_parameter (p := p) ψ non
  have nt : ZMod.stdAddChar (N := p) ≠ 1 := by
    rw [← TauCeti.FiniteField.stdAddChar_zmod p]
    exact TauCeti.FiniteField.stdAddChar_ne_one _
  exact ⟨h, nh, phase, traceCharacter_pole ψ _ nt h nh phase root v nv pos cop pole⟩

end DimensionGrowth.ArtinSchreierInfinity
