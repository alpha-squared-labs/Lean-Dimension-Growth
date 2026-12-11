/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.GoodTraceExistence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LAdicFrobeniusLevel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.TopCohomologyCountAlgClosed
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.TopCohomologyPointClassProof

/-! The top finite cohomology group of smooth proper geometric fibres and the point class on smooth geometric opens. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections
namespace DimensionGrowth.Marmon
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every binary precision gives the full cyclic group in the top degree. -/
theorem geometricTopCyclic {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    {Y : Scheme.{0}} (f : Y ⟶ Spec (.of K)) [IsProper f] (d : ℕ)
    [SmoothOfRelativeDimension d f] [ConnectedSpace Y] (a : ℕ) :
    Nonempty (Ext (constantModuleSheaf (ZMod (2^(a+1))) Y.smallEtaleTopology)
      (constantModuleSheaf (ZMod (2^(a+1))) Y.smallEtaleTopology) (2*d) ≃+ ZMod (2^(a+1))) :=
  nonempty_ext_unitSheaf_top_addEquiv_zmod_pow 2 (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : K))) f d a

/-- The mod-two point class has full order on every smooth geometric open. -/
theorem geometricBinaryPointClass (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)] :
    TopCohomologyPointClass 2 K :=
  topCohomologyPointClass 2 K (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : K)))

end DimensionGrowth.Marmon
