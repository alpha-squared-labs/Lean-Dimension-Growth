/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericAffineTests
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericRadicialModel
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericSmoothLisseTests
public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseGenericFieldTruncation
import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericClosedImmersion
import Mathlib.Order.SuccPred.ENat

/-! Induction over all immersed sources from smooth lisse ordinary direct
images in bounded generic dimension (Deligne, Th. finitude 1.9). -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k Λ : Type) [Field k] [IsSepClosed k] [NeZero (2 : k)] [CommRing Λ] [Finite Λ]
    (a : ℕ) (ann : ((2^a : ℕ) : Λ) = 0)

include a ann

private theorem smoothLisse_step {n : ℕ} (ih : GenericOrdinaryImagesBelow k Λ n)
    (test : SmoothLisseOrdinaryImagesThrough k Λ n) : GenericOrdinaryImagesBelow k Λ (n+1) := by
  apply genericOrdinaryImagesBelow_of_affineTests
  intro X Y S _ _ _ s _ _ b _ _ j _ _ F hc dim
  apply genericOrdinaryImages_of_radicialSmoothTests k Λ (n := n) _ s b j F hc
    (ENat.WithBot.lt_add_one_iff.mp (by simpa only [Nat.cast_add,Nat.cast_one] using dim))
  intro X' Y' S' _ _ _ _ s' _ _ b' _ _ j' _ _ F' c _ _ d O sm dense
  exact genericOrdinaryImages_of_smoothLisseTests k Λ ih test a ann s' b' j' F' c d O dense

/-- A single family of smooth lisse tests, through generic dimension n,
gives the full immersion theorem to that dimension, with arbitrary
constructible coefficients killed by the specified power of two. -/
theorem genericOrdinaryImagesBelow_of_smoothLisse {n : ℕ}
    (test : SmoothLisseOrdinaryImagesThrough k Λ n) : GenericOrdinaryImagesBelow k Λ (n+1) := by
  induction n with
  | zero => exact genericOrdinaryImagesBelow_one k Λ
  | succ n ih =>
    have low : SmoothLisseOrdinaryImagesThrough k Λ n := by
      intro X S _ _ s _ _ f _ _ _ F loc dim
      exact test s f F loc (dim.trans (by exact_mod_cast Nat.le_succ n))
    have lower : GenericOrdinaryImagesBelow k Λ (n+1) := by
      intro X Y S _ s _ _ b _ _ j _ _ F c dim
      exact ih low s b j F c dim
    intro X Y S _ s _ _ b _ _ j _ _ F c dim
    exact smoothLisse_step k Λ a ann (n := n+1) lower test s b j F c dim

end DimensionGrowth.Fourier
