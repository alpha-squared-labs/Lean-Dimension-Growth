/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightParameterCurveNormalization
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightCompactDirectImageWeights
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.EtaleBaseChange
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparableClosure

/-! Normalize a reduced marked section without losing an irreducible
étale cover. Geometric irreducibility is tested over finite separable
constant extensions using the same cartesian normalization square. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

/-- Stacks 07TD identifies the étale pullback of the normalization
with the normalization of the cover. This gives irreducibility over the
arithmetic field when the cover of the reduced section is irreducible. -/
theorem irreducibleCover_overNormalization {Y X : Scheme.{0}} [IsReduced X]
    (g : Y ⟶ X) [Etale g] [IrreducibleSpace Y]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    IrreducibleSpace (pullback (X.normalization hX) g : Scheme.{0}) := by
  have : IsReduced Y := isReduced_of_etale g
  have : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  let i := (isPullback_normalizationSchemeMap_of_etale g hX).isoPullback
  exact (Scheme.homeoOfIso i).irreducibleSpace_iff.mp inferInstance

/-- Normalizing a geometrically irreducible reduced variety preserves
geometric irreducibility over its original field of constants. -/
theorem geometricallyIrreducible_normalization (k : Type) [Field k] {X : Scheme.{0}}
    [IsReduced X] (f : X ⟶ Spec (.of k)) [GeometricallyIrreducible f]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    GeometricallyIrreducible (X.normalization hX ≫ f) := by
  apply ((geometricallyIrreducible_tfae_of_isSepClosure k _ _ (SeparableClosure k)).out 2 1).mp
  intro K _ _ _ _
  let b := Spec.algebraMap k K
  have : Etale b := etale_specMap_algebraMap_of_finite_separable k K
  let π := pullback.fst f b
  have : Etale π := MorphismProperty.pullback_fst f b ‹Etale b›
  have : IrreducibleSpace (pullback f b : Scheme.{0}) :=
    GeometricallyIrreducible.geometrically_irreducibleSpace _ _ _ (IsPullback.of_hasPullback f b)
  have : IrreducibleSpace (pullback (X.normalization hX) π : Scheme.{0}) := irreducibleCover_overNormalization π hX
  let square := (IsPullback.of_hasPullback (X.normalization hX) π).flip.paste_horiz (IsPullback.of_hasPullback f b).flip
  exact (Scheme.homeoOfIso square.flip.isoPullback).irreducibleSpace_iff.mp inferInstance

end DimensionGrowth
