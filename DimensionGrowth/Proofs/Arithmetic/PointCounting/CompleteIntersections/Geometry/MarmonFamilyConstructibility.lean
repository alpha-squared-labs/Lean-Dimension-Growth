/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonMiddleConstructibility
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional

/-! Constructibility on the integer coefficient space, including its
singular fibres and the fibre of residue characteristic two. -/

public section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
namespace DimensionGrowth.Marmon

variable {n r b : ℕ}

/-- For the projective family with the indicated multidegree, all higher
direct images of the constant binary sheaf are constructible (Stacks 0GL0). -/
theorem universalDirectImage_constructible (ds : Fin r → Fin (b+1)) (i : ℕ) :
    IsBigSiteConstructibleEtaleModule (familySite n r b)
      ((familySite n r b).obj _ familySite_contains_base) (ZMod 2)
      (((etaleModuleDirectImage.{0,0} (ZMod 2) (universalProjection (n := n) ds)).rightDerived i).obj
        (universalConstant ds)) := by
  let B := familySite n r b
  let X := B.obj _ (familySite_contains_total ds)
  let Y := B.obj _ (familySite_contains_base (n := n) (r := r) (b := b))
  let f := universalProjection (n := n) ds
  have : IsNoetherian Y.obj := inferInstanceAs (IsNoetherian (Spec (.of (ParameterRing n r b))))
  have : IsProper f := projectiveProjection_proper ..
  obtain ⟨hc, ht⟩ := universalConstant_constructible_torsion (n := n) ds
  apply (directImageConstructible_iff_lowerShriek ds i).2
  exact @lowerShriekConstructibilityInput B X Y ‹_› f IsProper.toIsSeparated
    IsProper.toLocallyOfFiniteType inferInstance (CompactificationOf.ofProper f) (ZMod 2) _ _
    (universalConstant ds) hc ht i

end DimensionGrowth.Marmon
