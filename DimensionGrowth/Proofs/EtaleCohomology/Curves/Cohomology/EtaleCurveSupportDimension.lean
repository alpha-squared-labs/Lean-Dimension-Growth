/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyCohomologyBound
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.IntegralMorphism
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.TorsionSheavesReduction
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ZeroUnconditional

/-! The numerical inputs for the zero- and one-dimensional supports in
Katz, Theorem 13. In dimension one the reduction of Stacks 03SC uses its
smooth-curve base case 0A5B. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.EtaleNearbyCycles

attribute [local instance high] Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology

variable {K : Type} [Field K] {V : Scheme.{0}} (f : V ⟶ Spec (.of K))
  [LocallyOfFiniteType f] [CompactSpace V]

include f in
/-- A finite-type scheme of dimension at most zero over a separably closed
field has no positive torsion étale cohomology, including the empty scheme. -/
theorem finiteTypeDimensionZero_bound [IsSepClosed K] (dim : topologicalKrullDim V ≤ 0) :
    Scheme.IsEtaleCohomologyBound V 0 := by
  have : IsFinite f := isFinite_of_finiteType_of_topologicalKrullDim_le_zero K f dim
  have : QuasiSeparatedSpace V := quasiSeparatedSpace_of_quasiSeparated f
  exact (V.etaleCohomologicalDimension_le_iff 0).mp
    ((Scheme.etaleCohomologicalDimension_le_of_isIntegralHom f).trans_eq (geometricField_cohomologicalDimension K))

variable [IsSeparated f]

include f in
/-- For dimensions at most one the bound 2r follows from the prime constant
coefficient case of Stacks 0A5B on smooth curves over the same field. -/
theorem finiteTypeCurve_bound_of_smoothPrime [IsAlgClosed K]
    (base : ∀ ℓ : ℕ, ℓ.Prime →
      CurveStatementsConstantOnSmoothCurves K (AddCommGrpCat.of (ULift.{1} (ZMod ℓ))))
    (r : ℕ) (small : r ≤ 1) (dim : topologicalKrullDim V ≤ r) :
    Scheme.IsEtaleCohomologyBound V ((2*r : ℕ) : ℕ∞) := by
  interval_cases r
  · exact finiteTypeDimensionZero_bound f (by simpa using dim)
  · intro F torsion q high
    apply (curveStatements_of_torsionSheafProperty_of_hasExt f (by simpa using dim) base F torsion).vanishing
    exact_mod_cast high

end DimensionGrowth.EtaleNearbyCycles
