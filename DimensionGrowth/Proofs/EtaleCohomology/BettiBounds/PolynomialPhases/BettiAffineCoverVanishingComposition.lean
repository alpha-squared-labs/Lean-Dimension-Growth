/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiSmoothCoverCompact
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityTorsionCoefficientDiagram

/-! A composite finite étale cover uses the base's affine vanishing
even when its intermediate covering scheme is disconnected. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.BettiPhaseGraph
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem smoothAffine_compositeCoverBinary {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)]
    {Z V U : Scheme.{0}} [IsAffine U] [PreconnectedSpace U] (d : ℕ)
    (l : Z ⟶ V) [IsFinite l] [Etale l] (p : V ⟶ U) [IsFinite p] [Etale p]
    (g : U ⟶ Spec (.of K)) [SmoothOfRelativeDimension d g] (f : V ⟶ Spec (.of K))
    (overBase : p ≫ g = f) (J : TauCeti.Compactification (l ≫ f)) (q : ℕ) (low : q < d) :
    Subsingleton (fourierStacksConstantCompactExt J.j (ZMod 2) q) := by
  let E : TauCeti.Compactification ((l ≫ p) ≫ g) :=
    TauCeti.Compactification.ofHom J.j J.p (J.obj.ι_π.trans (by rw [Category.assoc,overBase]))
  exact smoothEtaleCover_binaryCompactExt d (l ≫ p) g (EndpointOrthogonality.stacksCompactification E) q low

end DimensionGrowth.BettiPhaseGraph
