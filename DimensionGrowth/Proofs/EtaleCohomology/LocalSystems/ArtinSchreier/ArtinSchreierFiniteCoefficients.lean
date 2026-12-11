/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCharacterLine
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Finsupp.Fintype
public import Mathlib.NumberTheory.Padics.RingHoms

/-! Finite coefficient models for the additive-character sheaf. The
universal character over the 2-adic group ring reduces compatibly at
every finite level and specializes to the required 2-adic character. -/

@[expose] public noncomputable section
open scoped Classical

namespace DimensionGrowth.ArtinSchreierTwist.FiniteCoefficients

variable (k : Type) [Field k] [Fintype k]

abbrev Ring (R : Type) [CommRing R] := MonoidAlgebra R (Multiplicative k)
abbrev Level (n : ℕ) := Ring k (ZMod (2 ^ n))
abbrev Integral := Ring k ℤ_[2]

omit [Field k] in
theorem finite_level (n : ℕ) : Finite (Level k n) :=
  Finite.of_injective (MonoidAlgebra.coeffEquiv : Level k n ≃ (Multiplicative k →₀ ZMod (2 ^ n)))
    MonoidAlgebra.coeffEquiv.injective

def universal (R : Type) [CommRing R] : AddChar k (Ring k R) :=
  AddChar.toMonoidHomEquiv.symm (MonoidAlgebra.of R (Multiplicative k))

def change {R S : Type} [CommRing R] [CommRing S] (h : R →+* S) : Ring k R →+* Ring k S :=
  MonoidAlgebra.mapRingHom _ h

omit [Fintype k] in
theorem change_universal {R S : Type} [CommRing R] [CommRing S] (h : R →+* S) (a : k) :
    change k h (universal k R a) = universal k S a := by
  change MonoidAlgebra.mapRingHom _ h (MonoidAlgebra.single (Multiplicative.ofAdd a) 1) =
    MonoidAlgebra.single (Multiplicative.ofAdd a) 1
  rw [MonoidAlgebra.mapRingHom_single, map_one]

def reduce {m n : ℕ} (le : m ≤ n) : Level k n →+* Level k m :=
  change k (ZMod.castHom (pow_dvd_pow 2 le) (ZMod (2 ^ m)))

omit [Fintype k] in
theorem reduce_surjective {m n : ℕ} (le : m ≤ n) : Function.Surjective (reduce k le) := by
  intro z
  let h := ZMod.castHom (pow_dvd_pow 2 le) (ZMod (2 ^ m))
  obtain ⟨x, hx⟩ := Finsupp.mapRange_surjective h h.map_zero (ZMod.castHom_surjective _) z.coeff
  refine ⟨MonoidAlgebra.ofCoeff x, ?_⟩
  apply MonoidAlgebra.coeffEquiv.injective
  ext a
  exact DFunLike.congr_fun hx a

def modPow (n : ℕ) : Integral k →+* Level k n := change k (PadicInt.toZModPow n)

omit [Fintype k] in
theorem reduce_comp_modPow {m n : ℕ} (le : m ≤ n) :
    (reduce k le).comp (modPow k n) = modPow k m := by
  rw [reduce, modPow, modPow, change, change, change, ← MonoidAlgebra.mapRingHom_comp,
    PadicInt.zmod_cast_comp_toZModPow m n le]

omit [Fintype k] in
theorem compatible_levels {l m n : ℕ} (lm : l ≤ m) (mn : m ≤ n) :
    (reduce k lm).comp (reduce k mn) = reduce k (lm.trans mn) := by
  rw [reduce, reduce, reduce, change, change, change, ← MonoidAlgebra.mapRingHom_comp,
    ZMod.castHom_comp]

open EllipticArtinSchreier

/-- Specialization of the integral universal character to the specified
coefficient embedding of the original character. -/
def specialize (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) : Integral k →+* Coeff :=
  (MonoidAlgebra.lift ℤ_[2] Coeff (Multiplicative k) (twoAdicLift ι ψ).toMonoidHom).toRingHom

theorem specialize_universal (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (a : k) :
    specialize k ι ψ (universal k ℤ_[2] a) = twoAdicLift ι ψ a :=
  MonoidAlgebra.lift_of _ _

variable {k} {F Ω : Type} [Field F] [Algebra k F] [Field Ω] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {b : F}

/-- Change of coefficients on the rank-one geometric fibre is applied
pointwise to its equivariant functions. It commutes with Galois pullback. -/
def mapLine {R S : Type} [CommRing R] [CommRing S] (h : R →+* S) (θ : AddChar k R) (η : AddChar k S)
    (eq : ∀ a, h (θ a) = η a) (b : F) :
    coefficientLine θ (algebraMap F Ω b) →ₛₗ[h] coefficientLine η (algebraMap F Ω b) where
  toFun v := ⟨fun x ↦ h (v.val x), fun x a ↦ by
    change h (v.val (shift x a)) = η a * h (v.val x)
    rw [v.property, map_mul, eq]⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add h _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ map_mul h _ _)

theorem mapLine_galois {R S : Type} [CommRing R] [CommRing S] (h : R →+* S) (θ : AddChar k R) (η : AddChar k S)
    (eq : ∀ a, h (θ a) = η a) (g : Ω ≃ₐ[F] Ω) (v : coefficientLine θ (algebraMap F Ω b)) :
    mapLine h θ η eq b (lineAction θ b g v) = lineAction η b g (mapLine h θ η eq b v) := rfl

/-- Geometric transition maps at all finite levels of the universal character. -/
def reduceLine {m n : ℕ} (mn : m ≤ n) (b : F) :
    coefficientLine (universal k (ZMod (2^n))) (algebraMap F Ω b) →ₛₗ[reduce k mn]
      coefficientLine (universal k (ZMod (2^m))) (algebraMap F Ω b) :=
  mapLine (reduce k mn) _ _ (change_universal k _) b

end DimensionGrowth.ArtinSchreierTwist.FiniteCoefficients
