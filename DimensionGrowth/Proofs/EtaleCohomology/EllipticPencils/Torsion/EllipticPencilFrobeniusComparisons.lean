/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilFirstComparisons
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilFirstFiniteness

/-! The remaining three curve comparisons on the finite-dimensional first
compact cohomology of the original character and its geometric Frobenius. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits WeierstrassCurve
open scoped Classical ENNReal
namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
variable {k : Type} [Field k] [Fintype k] [NeZero (2 : k)] [NeZero (3 : k)]
  (m d e : k) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
  {z : GenericPoint (Alg k)} (root : z ^ Fintype.card k - z =
    algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k)) RatFunc.X)

/-- Euler characteristic, global trace, and weight on the specified pencil,
with its existing arithmetic action. -/
structure FrobeniusComparisons : Prop where
  gos : (Module.finrank Coeff (arithmeticCompactGroup m d e ι ψ 1) : ℝ≥0∞) + 4 =
    2 * ((kloostermanPunctures (fixedSquareDiscriminant m d e)).card : ℝ≥0∞) +
      pencilTotalSwan m d e ι ψ root
  trace : letI := Fintype.ofFinite (fieldPoints m d e k)
    (∑ x : fieldPoints m d e k, rationalDeckTrace m d e ι ψ x) =
      -ι (LinearMap.trace Coeff _ (arithmeticCompactFrobenius m d e ι ψ 1))
  weight : ∀ μ, (arithmeticCompactFrobenius m d e ι ψ 1).HasEigenvalue μ → ‖ι μ‖ ≤ residueSize k

theorem firstComparisons_iff_frobeniusComparisons :
    ArithmeticFirstComparisons m d e ι ψ root ↔ FrobeniusComparisons m d e ι ψ root :=
  ⟨fun h ↦ ⟨h.gos, h.trace, h.weight⟩,
   fun h ↦ ⟨arithmeticCompactFirst_finite m d e ι ψ, h.gos, h.trace, h.weight⟩⟩

theorem ellipticFourier_of_frobeniusComparisons {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
    (large : 3 < p) (nt : ψ ≠ 1) (h : FrobeniusComparisons m d e ι ψ root) :
    ‖∑ t : k with (fixedSquareDoubleCover m d e t).curve.IsElliptic,
      ψ t * ((fixedSquareDoubleCover m d e t).curve.frobeniusTrace : ℂ)‖ ≤ 16 * residueSize k :=
  ellipticFourier_of_firstComparisons m d e ι ψ root large nt
    ((firstComparisons_iff_frobeniusComparisons m d e ι ψ root).mpr h)

def UniformFrobeniusComparisons : Prop :=
  ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
    max 3 p₀ < ringChar k → ∀ (m d e : k) (ψ : AddChar k ℂ), ψ ≠ 1 →
    ∃ (ι : Coeff →+* ℂ) (z : GenericPoint (Alg k))
      (r : z ^ Fintype.card k - z = algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k)) RatFunc.X),
      FrobeniusComparisons m d e ι ψ r

theorem uniformSixteen_of_frobeniusComparisons (h : UniformFrobeniusComparisons) :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], max 3 p₀ < ringChar k →
      ∀ (m d e : k) (ψ : AddChar k ℂ), ψ ≠ 1 →
        ‖∑ t : k with (fixedSquareDoubleCover m d e t).curve.IsElliptic,
          ψ t * ((fixedSquareDoubleCover m d e t).curve.frobeniusTrace : ℂ)‖ ≤ 16 * residueSize k := by
  obtain ⟨p₀, cmp⟩ := h
  refine ⟨p₀, fun k _ _ hp m d e ψ nt ↦ ?_⟩
  have large := (le_max_left 3 p₀).trans_lt hp
  let : NeZero (2 : k) := ⟨Ring.two_ne_zero (by omega)⟩
  let : NeZero (3 : k) := ⟨fun eq ↦ large.not_ge
    (Nat.le_of_dvd (by decide) ((ringChar.spec k 3).mp (by simpa only [Nat.cast_ofNat] using eq)))⟩
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  let := ZMod.algebra k (ringChar k)
  obtain ⟨ι, z, r, point⟩ := cmp k hp m d e ψ nt
  exact ellipticFourier_of_frobeniusComparisons m d e ι ψ r large nt point

theorem uniformTrace_of_frobeniusComparisons (h : UniformFrobeniusComparisons) :
    FixedSquareEllipticTraceBound := by
  obtain ⟨p₀, bound⟩ := uniformSixteen_of_frobeniusComparisons h
  exact ⟨p₀, 16, bound⟩

end DimensionGrowth.FixedSquareEllipticOpen
