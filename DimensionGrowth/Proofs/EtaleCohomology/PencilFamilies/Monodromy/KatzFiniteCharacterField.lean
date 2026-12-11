/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilResidualCharacter
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzWittCharacterLevels
import Mathlib.RingTheory.IntegralDomain

/-! A finite residue field for the given complex character and its
chosen two-adic lift. Integral relations survive in the residue field. -/

public noncomputable section
namespace DimensionGrowth.Katz
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients FixedSquareEllipticOpen
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)

structure FiniteCharacterResidue where
  S : Type
  [field : Field S]
  [finite : Finite S]
  [binary : CharP S 2]
  reduction : Integral k →+* S
  onto : Function.Surjective reduction
  relations : RingHom.ker (specialize k ι ψ) ≤ RingHom.ker reduction
  values : ∀ a, reduction (universal k ℤ_[2] a) = 1 ↔ ψ a = 1

attribute [instance] FiniteCharacterResidue.field FiniteCharacterResidue.finite FiniteCharacterResidue.binary

/-- The image of a prime over two in the integral character order
already furnishes a finite field and preserves the character kernel. -/
def finiteCharacterResidue [NeZero (2:k)] : FiniteCharacterResidue ι ψ := by
  let r := (characterReduction_exists ι ψ).some
  let S := r.hom.range
  have : Finite (Level k 1) := finite_level k 1
  have : Finite S := Finite.of_surjective r.hom.rangeRestrict r.hom.rangeRestrict_surjective
  let := (Finite.isField_of_domain S).toField
  have : CharP S 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
    (Subtype.ext (CharP.cast_eq_zero ResidualCoeff 2))
  let b := r.hom.rangeRestrict.comp (modPow k 1)
  refine {
    S := S
    reduction := b
    onto := r.hom.rangeRestrict_surjective.comp (modPow_surjective (k := k) 1)
    relations := ?_
    values := ?_ }
  · intro x hx
    exact Subtype.ext (r.specializes hx)
  · intro a
    have e : (b (universal k ℤ_[2] a) : ResidualCoeff) = r.hom (universal k (ZMod (2^1)) a) :=
      congrArg r.hom (change_universal k _ a)
    exact ⟨fun h ↦ (r.universal_eq_one_iff a).mp (e.symm.trans (congrArg Subtype.val h)),
      fun h ↦ Subtype.ext (e.trans ((r.universal_eq_one_iff a).mpr h))⟩

variable {ι ψ} (c : FiniteCharacterResidue ι ψ)

@[expose] def FiniteCharacterResidue.character : AddChar k c.S :=
  c.reduction.toMonoidHom.compAddChar (universal k ℤ_[2])

theorem FiniteCharacterResidue.character_ne_one (nt : ψ ≠ 1) : c.character ≠ 1 := by
  intro h
  apply nt
  ext a
  exact (c.values a).mp (congrArg (fun χ : AddChar k c.S ↦ χ a) h)

end DimensionGrowth.Katz
