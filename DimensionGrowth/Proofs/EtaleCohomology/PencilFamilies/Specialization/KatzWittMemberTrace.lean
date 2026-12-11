/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzComplexPencilCharacter
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzAffinePencilTrace
public import Mathlib.RingTheory.Localization.FractionRing

/-! All terms of the original character-weighted proper-pencil trace
are computed inside the fraction field of the integral character model. -/

public noncomputable section
namespace DimensionGrowth.Katz.ComplexWittCharacter
variable {k : Type} [Field k] {ι : ℚ_[2] →+* ℂ} {ψ : AddChar k ℂ} (c : ComplexWittCharacter ι ψ)
local notation "W" => WittVector 2 c.S
local notation "L" => FractionRing (W)
local notation "j" => algebraMap (W) (L)

def rationalEmbedding : (L) →+* ℂ := IsFractionRing.lift c.injective

def rationalScalars : ℚ_[2] →+* (L) :=
  IsFractionRing.lift (g := (j).comp (wittBinaryHom c.S))
    ((IsFractionRing.injective (W) (L)).comp (wittBinaryHom_injective c.S))

theorem rationalEmbedding_scalars : c.rationalEmbedding.comp c.rationalScalars = ι := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[2])
  ext z
  change c.rationalEmbedding (c.rationalScalars (algebraMap ℤ_[2] ℚ_[2] z)) = _
  rw [rationalScalars,IsFractionRing.lift_algebraMap]
  change c.rationalEmbedding ((j) (wittBinaryHom c.S z)) = _
  rw [rationalEmbedding,IsFractionRing.lift_algebraMap]
  exact DFunLike.congr_fun c.scalars z

/-- The characteristic-zero character on the same field as the proper traces. -/
def rationalCharacter : AddChar k (L) :=
  ((j).toMonoidHom.comp (WittVector.teichmuller 2)).compAddChar c.character

theorem rationalEmbedding_value (t : k) : c.rationalEmbedding (c.rationalCharacter t) = ψ t :=
  (IsFractionRing.lift_algebraMap c.injective _).trans (c.values t)

/-- An arbitrary binary trace function can be combined with the character
in the one rational Witt field before applying the complex embedding. -/
theorem weightedSum [Fintype k] (t : k → ℚ_[2]) :
    c.rationalEmbedding (∑ x : k, c.rationalCharacter x * c.rationalScalars (t x)) =
      ∑ x : k, ψ x * ι (t x) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ (map_mul _ _ _).trans
    (congrArg₂ (· * ·) (c.rationalEmbedding_value x) (DFunLike.congr_fun c.rationalEmbedding_scalars (t x)))

end DimensionGrowth.Katz.ComplexWittCharacter
