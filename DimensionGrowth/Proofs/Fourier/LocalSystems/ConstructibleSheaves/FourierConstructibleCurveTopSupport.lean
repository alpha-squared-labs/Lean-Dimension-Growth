/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleTopSupport
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteBoundaryDimension
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtCurveTop

/-! The prescribed constructible Fourier tower on a curve, with its original
model and reductions. Its degree-two specialization vanishes without any
geometric cohomology input. The remaining dimensional inputs for `Claim.fourierSupport` start
with positive-dimensional boundaries and with surfaces for the leading Ext. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Module
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] {b p n m N : ℕ}
    {T : Twists k p n m} {size : T.size b} {z : Vec (Alg k) p} {w : Vec (Alg k) m}
    {dim : affineDim (T.domain z) = 1}

/-- At the uniform cutoff, every chosen realization on a curve has one
cyclic group per component at each precision. Its actual binary inverse
limit specializes to zero at each nontrivial character. -/
theorem FourierConstructibleTopRealization.curveTop
    (A : FourierConstructibleTopRealization (e := 0) T size z w dim N)
    (high : fourierConstructibleTopCutoff b < ringChar k) :
    (∀ a : ℕ, Nonempty ((fourierAmbientCutCompactDiagram (e := 0) (P := T.phasePolynomial z w)
      dim A.model A.selector 2).obj ⟨a⟩ ≃+ ({C | topComponent (T.domain z) C 1} → ZMod (2^a)))) ∧
      ∀ (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ), ψ ≠ 1 → IsZero (A.specialized ι ψ) := by
  have := A.additive
  have odd : ringChar k ≠ 2 := ne_of_gt ((le_max_left 2 _).trans_lt high)
  have large := (Twists.fourierTopComponentThreshold b).choose_spec k
    (((le_max_right _ _).trans (le_max_right _ _)).trans_lt high) p n m T size z 1 dim
  exact fourierAmbientCutCompact_phaseTop (e := 0) dim A.model A.y A.t A.g A.charts A.cover A.selector
    (fun a C ↦ A.restriction ((fourierAmbientIntegralLevels (e := 0) dim (T.phasePolynomial z w)).obj ⟨a⟩) C)
    large (fourierFiniteTypeDimensionBound_zero (Alg k)) (fourierStacksExtTopDegree_algCurve k odd)

/-- The original rank in degree two vanishes outside the level exceptions
when compared to the selected model and selector in the `Claim.fourierSupport` rank comparison. -/
theorem fourierConstructibleCurveTopRank_zero (H : EtaleData) (compare : FourierConstructibleTopRankComparison H)
    (T : Twists k p n m) (size : T.size b) (unit : T.unit = 1) (finite : T.finiteFibres)
    (z : Vec (Alg k) p) (w : Vec (Alg k) m) (dim : affineDim (T.domain z) = 1)
    (high : fourierConstructibleTopCutoff b < ringChar k) (off : w ∉ T.levelExceptions 1 z)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) : H.rank T.family ψ (Fin.append z w) 2 = 0 := by
  let A := fourierChosenConstructibleTop (e := 0) T size z w dim high off
  obtain ⟨ι,heq⟩ := compare b k high p n m T size unit finite z w 0 dim off ψ nt
  have := ModuleCat.isZero_iff_subsingleton.mp ((A.curveTop high).2 ι ψ nt)
  exact heq.trans (finrank_zero_of_subsingleton (M := A.specialized ι ψ))

/-- On a curve the support of the original rank in degree two has the
component-span codimension bound for every requested codimension. -/
theorem fourierConstructibleCurveTopRank_codim (H : EtaleData) (compare : FourierConstructibleTopRankComparison H)
    (T : Twists k p n m) (size : T.size b) (unit : T.unit = 1) (finite : T.finiteFibres)
    (z : Vec (Alg k) p) (dim : affineDim (T.domain z) = 1) (high : fourierConstructibleTopCutoff b < ringChar k)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (a : ℕ)
    (span : ∀ C, topComponent (T.domain z) C 1 → a ≤ finrank (Alg k) (outputDirections (T.D z) C)) :
    codimAtLeast {w | H.rank T.family ψ (Fin.append z w) 2 ≠ 0} a := by
  have curve : affineDim (T.domain z) = ↑(1 : ℕ) := by simpa using dim
  apply fourier_topSupport_codim (T.domain z) curve (fun x ↦ eval (Fin.append z x) (geometric T.phase)) (T.D z) _ _ span
  intro w nonzero
  apply (T.levelExceptions_iff z w curve zero_lt_one).mp
  by_contra off
  exact nonzero (fourierConstructibleCurveTopRank_zero H compare T size unit finite z w dim high off ψ nt)

/-- For detection of constant top components, only positive-dimensional
boundary estimates and constant Ext calculations in dimension at least two
remain as geometric inputs. -/
theorem topPhaseComponents_of_constructibleTopRank_from_surfaces (H : EtaleData)
    (bound : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ e, FourierFiniteTypeDimensionBound (Alg k) (e+1))
    (degree : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ e, FourierStacksExtTopDegree (Alg k) (e+2))
    (compare : FourierConstructibleTopRankComparison H) : TopPhaseComponentInput H false := by
  apply topPhaseComponents_of_constructibleTopRank H _ _ compare
  · intro k _ _ odd e
    cases e with
    | zero => exact fourierFiniteTypeDimensionBound_zero (Alg k)
    | succ e => exact bound k odd e
  · intro k _ _ odd e
    cases e with
    | zero => exact fourierStacksExtTopDegree_algCurve k odd
    | succ e => exact degree k odd e

/-- Full untwisted `Claim.fourierSupport` for the same realization and the same rank
comparison, with geometric inputs confined to the remaining dimensions. -/
theorem fourierSupport_of_constructibleTopRank_from_surfaces (H : EtaleData) (fourier : Claim.perverseFourierInput H)
    (bound : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ e, FourierFiniteTypeDimensionBound (Alg k) (e+1))
    (degree : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ e, FourierStacksExtTopDegree (Alg k) (e+2))
    (compare : FourierConstructibleTopRankComparison H) : supportStatement H false :=
  fourierSupport_of_topPhaseComponents H false fourier
    (topPhaseComponents_of_constructibleTopRank_from_surfaces H bound degree compare)

end DimensionGrowth
