/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightSelectedRadicialDescent
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightSelectedSmoothSurfaceLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Bounded

/-! Dimension induction for the selected Artin–Schreier–Kummer compact
rows on arbitrary Noetherian sources over a finite-field parameter. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Topology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier KummerSign DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace qsNoetherian
attribute [local irreducible] characterOrder characterCoefficientField

variable {k K A : Type} [Field k] [Fintype k] [Field K] [Fintype K] [CommRing A] [Nontrivial A] [Algebra k A]
    (r u : A) (unit : IsUnit u) (two : IsUnit (2:A)) (et : Algebra.Etale A (Cover u))
    (C : OpenClosedCut (Spec (.of A))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
local notation "O" => ↥(characterOrder ι ψ)
local notation "D" => selectedOrderDiagram r u C ι ψ et
local notation "pull" z:arg => etaleModuleInverseImage.{0,0} (O) (z)

include unit two odd in
/-- Every finite bound on generic relative dimension suffices for all
degrees, all dyadic levels and all geometric marks of the actual towers. -/
theorem selectedRowsInEveryDimension (n : ℕ) : SelectedRowsInDimension r u et C ι ψ K n := by
  induction n with
  | zero =>
    intro X S _ _ _ _ f _ s g _ _ J bound
    apply selectedRowsInDimension_one r u unit two et C ι ψ odd f s g J
    exact bound.trans (by decide)
  | succ n lower =>
    apply selectedRowsInDimension_of_irreducible
    intro X S _ _ _ _ _ f _ s g _ _ J dim
    apply selectedOrderRows_of_radicialSmoothLoci r u unit two et C ι ψ odd f s g J (n+1) dim
    intro Y T _ _ _ _ _ h _ a q _ _ M bound U ne sm
    exact selectedOrderRows_smoothOpenSucc r u unit two et C ι ψ odd h a q M n lower bound U ne

include unit two odd in
/-- All compact rows of an arbitrary constructible selection of the
signed character order tower have finite lisse levels and real companions
on a common nonempty affine parameter open, for any compactification. -/
theorem selectedOrderRows_allDimensions {X S : Scheme.{0}} [IsNoetherian X] [IsIntegral S] [IsNormal S] [IsAffine S]
    (f : S ⟶ Spec (.of K)) [LocallyOfFiniteType f] (s : X ⟶ Spec (.of A))
    (g : X ⟶ S) [LocallyOfFiniteType g] [IsSeparated g] (J : CompactificationOf (Over.mk g)) :
    denseCompactOrderRows ι ψ f g J ((D) ⋙ pull s) := by
  have : QuasiCompact g := quasiCompact_of_compactSpace _
  obtain ⟨n,bound⟩ := exists_topologicalKrullDim_fiber_le g
  exact selectedRowsInEveryDimension r u unit two et C ι ψ odd n f s g J (bound (genericPoint S))

end DimensionGrowth.Deligne
