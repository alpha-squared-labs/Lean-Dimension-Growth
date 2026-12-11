/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteCoefficientExt
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricSupport
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleVanishingAnnihilator
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.SeparatedSupportVanishing

/-! SGA 4 XIV, cohomological dimension in terms of support, for the module
Ext groups in the global specialization exact sequence. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections Stacks.EtaleCohomology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasExt.standard
variable {R K : Type} [CommRing R] [Field K] {X : Scheme.{0}}
  (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [IsSeparated f] [CompactSpace X]
local notation "M" => ModuleCat.{0} R
local notation "C" => (constantSheaf X.smallEtaleTopology M).obj (ModuleCat.of R R)

include f in
/-- The bound on every separated finite-type scheme of dimension at most r
suffices for every module sheaf supported in dimension at most r. A single
positive integer annihilates the sheaf over the original scalar ring. -/
theorem supportedModuleExt_vanish_of_separatedBound
    (G : Sheaf X.smallEtaleTopology M) (N : ℕ) (pos : 0 < N) (ann : N • 𝟙 G = 0)
    (r p : ℕ) (supp : supportDimLE G r) (high : 2*r < p)
    (cd : ∀ (Z : Scheme.{0}) (g : Z ⟶ Spec (.of K)) [LocallyOfFiniteType g] [IsSeparated g] [CompactSpace Z],
      topologicalKrullDim Z ≤ r → Scheme.IsEtaleCohomologyBound Z ((2*r : ℕ) : ℕ∞)) :
    Subsingleton (Abelian.Ext.{1} (C) G p) := by
  let H := (sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}).obj (underlyingAbelian G)
  have h := subsingleton_H_of_smallEtaleSupport_subset_of_separatedBound K f r ((2*r : ℕ) : ℕ∞) cd H
    (coefficientAnnihilator_liftedTorsion G N pos ann) (fun {x} hx ↦ trdeg_le_of_mem_liftedSupport f G r supp x hx) p
    (by exact_mod_cast high)
  exact (constantModuleExt_liftedCohomology X G p).injective.subsingleton

end DimensionGrowth.EtaleNearbyCycles
