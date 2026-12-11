/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierLineResidual
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzWittCharacterLevels
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzWittCharacterLevels
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.NumberTheory.Padics.PadicIntegers

/-! The finite Fourier integrals for the reductions of one binary Witt character. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open Katz
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] (S : Type) [Field S] [Finite S] [CharP S 2]
variable (ψ : AddChar k S) (r : ℕ)
local notation "A" => wittCharacterLevel S r

theorem fourierWittLevel_finite : Finite (A) :=
  Nat.finite_of_card_ne_zero (by rw [wittCharacterLevel_card]; exact pow_ne_zero _ Nat.card_pos.ne')

attribute [local instance] fourierWittLevel_finite

omit [Finite S] in
/-- The lifted additive character has zero sum at every precision, including
rings with nilpotents. The sum vanishes before reduction in the Witt domain. -/
theorem fourierWittCharacter_sum (nt : ψ ≠ 1) : ∑ a : k, wittLevelCharacter S r ψ a = 0 := by
  let θ : AddChar k (WittVector 2 S) := (WittVector.teichmuller 2).compAddChar ψ
  have ne : θ ≠ 1 := by
    intro h
    apply nt
    ext a
    have e := congrArg (fun χ : AddChar k (WittVector 2 S) ↦ (χ a).coeff 0) h
    change (WittVector.teichmuller 2 (ψ a)).coeff 0 = (1 : WittVector 2 S).coeff 0 at e
    simpa using e
  let π := Ideal.Quotient.mk (Ideal.span ({(2 : WittVector 2 S)} : Set _) ^ (r+1))
  unfold wittLevelCharacter
  change ∑ a : k, π (θ a) = 0
  rw [← map_sum, AddChar.sum_eq_zero_of_ne_one ne, map_zero]

omit [Finite S] in
/-- The geometric cardinal is invertible at each positive binary precision. -/
theorem fourierWittLevel_cardUnit (odd : ringChar k ≠ 2) : IsUnit (Fintype.card k : A) := by
  have q : IsUnit (Fintype.card k : ℤ_[2]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, Nat.coprime_two_left, Nat.odd_iff]
    exact FiniteField.odd_card_of_char_ne_two odd
  exact_mod_cast (q.map (wittCharacterLevelScalars S r).algebraMap)

local notation "M₀" => EtaleModules.{0,0} (A) (Spec (.of (Polynomial k)))
local notation "p" => affineLineStructureMap k
variable (B : BigEtaleSite.{0})
    (j : CompactificationOf (Over.mk (affineLineStructureMap k)))

set_option maxHeartbeats 900000 in
/-- For a fixed nontrivial residual character the normalized square preserves
ordinary cohomological gaps at all positive precisions of its Witt lift. -/
theorem normalizedWittLineSquare_vanishes (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (jQ : CompactificationOf (Over.mk (tripleProduct₂₃ (p) (p) (p) ≫ pullback.snd (p) (p))))
    (X : DerivedCategory.Plus (M₀)) (a : ℤ) (n : ℕ) (lo : X.IsGE a) (hi : X.IsLE (a+n))
    (hc : ∀ q, a ≤ q → q ≤ a+n → IsConstructibleEtaleModule (A) ((DerivedCategory.Plus.homologyFunctor (M₀) q).obj X))
    (i : ℤ) (van : IsZero ((DerivedCategory.Plus.homologyFunctor (M₀) i).obj X)) :
    IsZero ((DerivedCategory.Plus.homologyFunctor (M₀) i).obj
      ((normalizedLineTransform k (A) (wittLevelCharacter S r ψ) B (fourierOriginLift k) j).obj
        ((normalizedLineTransform k (A) (wittLevelCharacter S r ψ) B (fourierOriginLift k) j).obj X))) :=
  normalizedLineSquare_vanishes k (A) (wittLevelCharacter S r ψ) B (fourierOriginLift k) j jQ
    (fourierWittCharacter_sum k S ψ r nt) (fourierWittLevel_cardUnit k S r odd) X a n lo hi hc i van

end DimensionGrowth.Fourier
