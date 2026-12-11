/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierAmbientCoverProducts
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-! Specialization of an actual binary tower of modules over the integral
group ring from its finite additive component coordinates. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier EtaleCompactSections
variable {k : Type} [Field k] [Fintype k] {J : Type} [Finite J]
  (D : ℕᵒᵖ ⥤ ModuleCat.{0} (Integral k))
  (groups : ∀ n : ℕ, Nonempty (D.obj ⟨n⟩ ≃+ (J → ZMod (2^n)))) (large : 2^Nat.card J < ringChar k)

include groups large in
/-- Every integral deck scalar acts trivially on the given inverse limit.
The transition maps are those of the specified module diagram. -/
theorem fourierIntegralTower_fixed (a : k) (x : ↑(limit D)) : universal k ℤ_[2] a • x = x := by
  apply Concrete.limit_ext D
  intro t
  refine ((limit.π D t).hom.map_smul (universal k ℤ_[2] a) x).trans ?_
  let eqv := (groups t.unop).some
  cases isEmpty_or_nonempty J with
  | inl empty => exact eqv.injective (Subsingleton.elim _ _)
  | inr inhabited =>
    let := Fintype.ofFinite J
    rw [Nat.card_eq_fintype_card] at large
    have lower : 2^1 ≤ 2^Fintype.card J := Nat.pow_le_pow_right (by decide) Fintype.card_pos
    exact twoPowerFamily_character_fixed eqv (universal k ℤ_[2]) (by omega) large a _

include groups large in
/-- Specializing the actual limit at any nontrivial complex character gives
the zero module, without choosing a compatible basis for its finite levels. -/
theorem fourierIntegralTower_specialize (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit D)) := by
  obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp nt
  have moved : specialize k ι ψ (universal k ℤ_[2] a) ≠ 1 := by
    rw [specialize_universal]
    intro eq
    exact ha (by simpa only [twoAdicLift_apply,map_one] using congrArg ι eq)
  exact extendScalars_zero_of_fixedScalar _ _ moved (fourierIntegralTower_fixed D groups large a)

end DimensionGrowth
