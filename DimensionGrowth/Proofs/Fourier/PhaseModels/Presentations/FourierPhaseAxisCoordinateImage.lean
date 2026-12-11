/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalPhaseAxisBoundary
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension

/-! Schematic images in the original affine coordinates of a generic
phase-line branch. The coordinate image itself supplies an affine model. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist

variable {Ω E A : Type} [Field Ω] [Field E] [Algebra (RatFunc Ω) E] [Algebra Ω E]
    [IsScalarTower Ω (RatFunc Ω) E] [FiniteDimensional (RatFunc Ω) E]
    [CommRing A] [Algebra Ω A] [Algebra.FiniteType Ω A]

/-- A finite type coordinate image in a finite extension of the rational
function field is a curve as soon as it contains the actual parameter. -/
theorem phaseAxis_coordinateImage_dimension (f : A →ₐ[Ω] E) (r : A)
    (value : f r = algebraMap (RatFunc Ω) E RatFunc.X) : ringKrullDim f.range = 1 := by
  have : Algebra.FiniteType Ω f.range := Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have : Algebra.IsAlgebraic (Polynomial Ω) (RatFunc Ω) := IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial Ω))
  have line : Algebra.trdeg Ω (RatFunc Ω) = 1 := by
    simpa using ((IsTranscendenceBasis.polynomial PUnit.{1} Ω).algebraMap_comp
      (A := RatFunc Ω)).cardinalMk_eq_trdeg.symm
  have degree : Algebra.trdeg Ω E = 1 := by
    rw [← trdeg_add_eq Ω (RatFunc Ω) (A := E),trdeg_eq_zero (R := RatFunc Ω),add_zero,line]
  have upper := trdeg_le_of_injective f.range.val Subtype.val_injective
  have transcendental : Algebra.Transcendental Ω f.range := by
    refine ⟨f.rangeRestrict r,fun alg ↦ RatFunc.transcendental_X (K := Ω) ?_⟩
    apply (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom Ω (RatFunc Ω) E) (algebraMap (RatFunc Ω) E).injective).mp
    change IsAlgebraic Ω (algebraMap (RatFunc Ω) E RatFunc.X)
    rw [← value]
    exact alg.algHom f.range.val
  have h : Algebra.trdeg Ω f.range = 1 := le_antisymm (upper.trans_eq degree)
    (Cardinal.one_le_iff_ne_zero.mpr (trdeg_ne_zero_iff.mpr transcendental))
  rw [finiteType_dimension_eq_trdeg (k := Ω),h]
  simp

/-- On the image of the original affine coordinates, every compactification
has the finite character groups of the branch, including singular image models. -/
theorem phaseAxis_coordinateImage_groups {k : Type} [Field k] [Fintype k] [Algebra k Ω] [IsAlgClosed Ω]
    (odd : ringChar k ≠ 2) (small : Module.finrank (RatFunc Ω) E < ringChar k)
    (f : A →ₐ[Ω] E) (r : A) (value : f r = algebraMap (RatFunc Ω) E RatFunc.X) :
    let V := f.range
    letI := ((algebraMap Ω V).comp (algebraMap k Ω)).toAlgebra
    Nonempty (TauCeti.Compactification (Spec.algebraMap Ω V)) ∧
    ∀ M : TauCeti.Compactification (Spec.algebraMap Ω V), FourierCurveTopGroups (k := k) (f.rangeRestrict r) M.j := by
  let V := f.range
  let := ((algebraMap Ω V).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω V := .of_algebraMap_eq' rfl
  have : Algebra.FiniteType Ω V := Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have dim := phaseAxis_coordinateImage_dimension f r value
  refine ⟨finiteTypeAffine_hasCompactification Ω V,fun M ↦ ?_⟩
  exact markedLine_integralCurve_topGroups (k := k) (Ω := Ω) (E := E) odd
    (Nat.not_dvd_of_pos_of_lt Module.finrank_pos small) dim V.val.toRingHom Subtype.val_injective _ value M

end DimensionGrowth
