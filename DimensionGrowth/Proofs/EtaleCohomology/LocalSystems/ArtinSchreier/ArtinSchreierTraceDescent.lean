/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierTwistCharacter
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierPolynomialSwan
public import TauCeti.NumberTheory.AddCharacter.FiniteField

/-! The quotient of the q-element additive torsor giving the original
complex character over an arbitrary finite field. In degree f over the prime
field its coordinate is the additive trace polynomial in h times the
original coordinate. -/

@[expose] public noncomputable section
open scoped Classical IntermediateField WithZero
open Finset Module

namespace DimensionGrowth.ArtinSchreierInfinity

variable {A : Type*} [Field A]

def traceSum (p n : ℕ) (a : A) : A := ∑ i ∈ range n, a ^ (p ^ i)

private theorem traceSum_as_difference (p : ℕ) [Fact p.Prime] [CharP A p] (n : ℕ) (a : A) :
    traceSum p n a ^ p - traceSum p n a = a ^ (p ^ n) - a := by
  induction n with
  | zero => simp [traceSum, (Fact.out : p.Prime).ne_zero]
  | succ n ih =>
    rw [show traceSum p (n + 1) a = traceSum p n a + a ^ (p ^ n) from sum_range_succ _ _,
      add_pow_char, ← pow_mul, pow_succ]
    linear_combination ih

private theorem map_traceSum {B : Type*} [Field B] (f : A →+* B) (p n : ℕ) (a : A) :
    f (traceSum p n a) = traceSum p n (f a) := by simp [traceSum, map_sum, map_pow]

private theorem traceSum_sub (p : ℕ) [Fact p.Prime] [CharP A p] (n : ℕ) (a b : A) :
    traceSum p n (a - b) = traceSum p n a - traceSum p n b := by
  simp only [traceSum, sub_pow_char_pow, sum_sub_distrib]

variable {k F Ω : Type*} [Field k] [Fintype k] [Field F] [Field Ω]
  [Algebra k F] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

omit [CharP k p] in
/-- The character parameter is nonzero and retains the given character of
the entire finite field, including when its restriction to the prime field
is trivial. -/
theorem exists_trace_parameter (ψ : AddChar k ℂ) (non : ψ ≠ 1) :
    ∃ h : k, h ≠ 0 ∧ ∀ a : k, ψ a = ZMod.stdAddChar (Algebra.trace (ZMod p) k (h * a)) := by
  obtain ⟨h, ⟨nh, eq⟩, _⟩ := TauCeti.FiniteField.existsUnique_ne_zero_mulShift_stdAddChar_eq non
  refine ⟨h, nh, fun a ↦ ?_⟩
  rw [← eq, AddChar.mulShift_apply, TauCeti.FiniteField.stdAddChar_apply (p := p)]

/-- The coordinate of the degree-p quotient of the q-element torsor. -/
def traceRoot (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k] (h : k) (z : Ω) : Ω :=
  traceSum p (finrank (ZMod p) k) (algebraMap k Ω h * z)

theorem traceRoot_equation (h : k) {z : Ω} {r : F}
    (root : z ^ Fintype.card k - z = algebraMap F Ω r) :
    (traceRoot p h z) ^ p - traceRoot p h z = algebraMap F Ω (algebraMap k F h * r) := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have card : p ^ finrank (ZMod p) k = Fintype.card k := by
    simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K := ZMod p) (V := k)).symm
  rw [traceRoot, traceSum_as_difference, card, mul_pow, ← map_pow, FiniteField.pow_card, map_mul,
    ← IsScalarTower.algebraMap_apply k F Ω, ← mul_sub, root]

theorem traceRoot_displacement (h : k) {z : Ω} {r : F}
    (root : z ^ Fintype.card k - z = algebraMap F Ω r) (g : Gal(Ω/F)) :
    g (traceRoot p h z) - traceRoot p h z =
      (ZMod.cast (Algebra.trace (ZMod p) k (h * (ArtinSchreierTwist.translation root g).toAdd)) : Ω) := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  let c := (ArtinSchreierTwist.translation root g).toAdd
  have fixed : g (algebraMap k Ω h) = algebraMap k Ω h := by
    rw [IsScalarTower.algebraMap_apply k F Ω, g.commutes]
  have trace_eq : traceSum p (finrank (ZMod p) k) (h * c) =
      algebraMap (ZMod p) k (Algebra.trace (ZMod p) k (h * c)) := by
    rw [FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_zmod, traceSum]
  calc
    _ = traceSum p (finrank (ZMod p) k) (algebraMap k Ω (h * c)) := by
      change g.toRingHom (traceSum p _ _) - traceSum p _ _ = _
      rw [map_traceSum, map_mul, show g.toRingHom (algebraMap k Ω h) = _ from fixed,
        ← traceSum_sub, ← mul_sub, map_mul, ArtinSchreierTwist.translation_spec root g]
      rfl
    _ = algebraMap k Ω (algebraMap (ZMod p) k (Algebra.trace (ZMod p) k (h * c))) := by
      rw [← map_traceSum, trace_eq]
    _ = _ := DFunLike.congr_fun (RingHom.ext_zmod
      ((algebraMap k Ω).comp (algebraMap (ZMod p) k)) (ZMod.castHom dvd_rfl Ω)) _

/-- The trace-coordinate descent preserves the character over its original
coefficient field, on the full Galois group. -/
theorem character_traceRoot_of_factor {C : Type*} [Field C] (ψ : AddChar k C)
    (θ : AddChar (ZMod p) C) (h : k)
    (phase : ∀ a : k, ψ a = θ (Algebra.trace (ZMod p) k (h * a)))
    {z : Ω} {r : F} (root : z ^ Fintype.card k - z = algebraMap F Ω r)
    [CharP F p] :
    ArtinSchreierTwist.character ψ root =
      primeCharacter θ (traceRoot_equation (p := p) h root) := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  let rp := traceRoot_equation (p := p) h root
  apply MonoidHom.ext
  intro g
  have tr : (TauCeti.ArtinSchreier.translationHom rp g).toAdd =
      Algebra.trace (ZMod p) k (h * (ArtinSchreierTwist.translation root g).toAdd) := by
    apply (ZMod.castHom (m := p) dvd_rfl Ω).injective
    change (ZMod.cast _ : Ω) = ZMod.cast _
    have image := TauCeti.ArtinSchreier.aut_apply_eq_add_translationHom rp g
    have displacement := traceRoot_displacement (p := p) h root g
    linear_combination displacement - image
  rw [ArtinSchreierTwist.character, primeCharacter, MonoidHom.inv_apply, MonoidHom.inv_apply, inv_inj]
  apply Units.ext
  change ψ (ArtinSchreierTwist.translation root g).toAdd =
    θ (TauCeti.ArtinSchreier.translationHom rp g).toAdd
  rw [tr, phase]

/-- The complex realization with the standard character of the prime field. -/
theorem character_traceRoot (ψ : AddChar k ℂ) (h : k)
    (phase : ∀ a : k, ψ a = ZMod.stdAddChar (Algebra.trace (ZMod p) k (h * a)))
    {z : Ω} {r : F} (root : z ^ Fintype.card k - z = algebraMap F Ω r)
    [CharP F p] :
    ArtinSchreierTwist.character ψ root =
      primeCharacter ZMod.stdAddChar (traceRoot_equation (p := p) h root) :=
  character_traceRoot_of_factor ψ ZMod.stdAddChar h phase root

end DimensionGrowth.ArtinSchreierInfinity
