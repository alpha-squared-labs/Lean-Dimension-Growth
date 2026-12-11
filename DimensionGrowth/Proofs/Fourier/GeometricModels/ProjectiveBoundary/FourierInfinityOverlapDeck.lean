/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityInterior

/-! Equivariance on the overlap with the specific Artin–Schreier deck maps
that occur in the weighted norm defining the Fourier character sheaf. -/

public noncomputable section
open Polynomial
namespace DimensionGrowth.Fourier
open ArtinSchreierTwist
set_option autoImplicit false
set_option quotPrecheck false
variable {A : Type} [CommRing A] (p e n : ℕ) [Fact p.Prime] [CharP A p]
    (card : n = p^e) (two : 2 ≤ n) (c : A) (hc : c^n = c) (ξ : A) (y : Aˣ)

private def translateOfCard : AdjoinRoot (infinityFinitePolynomial n ξ y) ≃ₐ[A]
    AdjoinRoot (infinityFinitePolynomial n ξ y) := by
  subst n
  exact infinityFiniteDeck p e two c hc ξ y

private theorem translateOfCard_root :
    translateOfCard p e n card two c hc ξ y (AdjoinRoot.root (infinityFinitePolynomial n ξ y)) *
      (1 + algebraMap A _ c * AdjoinRoot.root (infinityFinitePolynomial n ξ y)) =
        AdjoinRoot.root (infinityFinitePolynomial n ξ y) := by
  subst n
  change (infinityFiniteDeck p e two c hc ξ y).toAlgHom _ * _ = _
  rw [infinityFiniteDeck_toAlgHom]
  exact infinityFiniteTranslation_root p e two c hc ξ y

variable (k : Type) [Field k] [Fintype k] [Algebra k A] (qcard : Fintype.card k = p^e)
    (a : k) (ξ₀ : Aˣ)
local notation "t₀" => AdjoinRoot.root (infinityFinitePolynomial (Fintype.card k) (ξ₀:A) y)
local notation "T" => AdjoinRoot (infinityFinitePolynomial (Fintype.card k) (ξ₀:A) y)
local notation "r₀" => ((ξ₀⁻¹*y : Aˣ):A)
local notation "S" => Cover k (r₀)
local notation "z" => generator k (r₀)
local notation "E" => infinityInteriorCoverIso k ξ₀ y
local notation "σ" => (deck k (r₀) a).val
local notation "b" => algebraMap k A a

/-- The compactified cover automorphism for a translation by a field element. -/
def infinityFieldDeck (ξ : A) : AdjoinRoot (infinityFinitePolynomial (Fintype.card k) ξ y) ≃ₐ[A]
    AdjoinRoot (infinityFinitePolynomial (Fintype.card k) ξ y) :=
  translateOfCard p e _ qcard Fintype.one_lt_card (b) (by rw [← map_pow, FiniteField.pow_card]) ξ y

/-- The algebra isomorphism on the overlap intertwines the actual extended
deck automorphism with the one used in the construction of the phase sheaf. -/
theorem infinityInteriorCoverIso_deck :
    (E).toRingEquiv.toRingHom.comp (infinityFieldDeck p e y k qcard a (ξ₀:A)).toRingEquiv.toRingHom =
      (σ).comp (E).toRingEquiv.toRingHom := by
  let d := infinityFieldDeck p e y k qcard a (ξ₀:A)
  have over (x : A) : (σ) (algebraMap A (S) x) = algebraMap A (S) x :=
    DFunLike.congr_fun (deck k (r₀) a).property x
  apply AdjoinRoot.ringHom_ext
  · ext x
    change (E) (d (algebraMap A (T) x)) = (σ) ((E) (algebraMap A (T) x))
    rw [d.commutes, (E).commutes, over]
  · let u := (E) (t₀)
    let v := (E) (d (t₀))
    let C := algebraMap k (S) a
    have one : (z) * u = 1 := infinityInteriorCoverIso_root k ξ₀ y
    have sp := congrArg (E) (translateOfCard_root p e _ qcard Fintype.one_lt_card (b)
      (by rw [← map_pow, FiniteField.pow_card]) (ξ₀:A) y)
    rw [map_mul,map_add,map_one,map_mul,(E).commutes,← IsScalarTower.algebraMap_apply k A (S)] at sp
    change v * (1+C*u) = u at sp
    have inv : v*((z)+C) = 1 := by linear_combination (z) * sp - (v*C-1) * one
    have moved := congrArg (σ) one
    rw [map_mul,map_one,deck_generator] at moved
    change ((z)+C) * (σ) u = 1 at moved
    change v = (σ) u
    calc
      _ = v * (((z)+C) * (σ) u) := by rw [moved,mul_one]
      _ = _ := by rw [← mul_assoc,inv,one_mul]

end DimensionGrowth.Fourier
