/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleOpenObjectCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleComponentCompactification

/-! Cohomology of a finite étale cover on the disjoint union of
its component compactifications, with arbitrary module coefficients. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
namespace DimensionGrowth.EtaleCompactSections.IntegralEtaleComponentFamily
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V U : Scheme.{0}} {p : V ⟶ U} (F : IntegralEtaleComponentFamily p)
  {C : F.ι → Scheme.{0}} (j : ∀ i, (F.opens i).toScheme ⟶ C i) [∀ i, IsOpenImmersion (j i)]
  {R : Type} [CommRing R]
local instance compactificationIndexFinite : Finite F.ι := F.finite

/-- For arbitrary module coefficients and all degrees, compact cohomology
on the assembled curve splits into compact cohomology on the components. -/
def compactificationCohomology (M : Sheaf V.smallEtaleTopology (ModuleCat.{0} R)) (n : ℕ) :
    compactCohomology (F.compactificationMap j) M n ≃+
      ∀ i, compactCohomology (j i) ((arithmeticPullback (F.opens i).ι (ModuleCat.{0} R)).obj M) n := by
  apply disjointOpenCompactCohomology (fun i ↦ Sigma.ι C i) _ _ (F.compactificationMap j)
    (fun i ↦ (F.opens i).ι) j (F.compactificationMap_pullback j)
  · exact Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ((sigmaOpenCover C).exists_eq x)
  · exact fun i k ne ↦ Opens.coe_disjoint.mpr (disjoint_opensRange_sigmaι C i k ne)

/-- A constant module on the original cover has the same constant module
on every component. -/
def compactificationConstantCohomology (M : ModuleCat.{0} R) (n : ℕ) :
    compactCohomology (F.compactificationMap j) ((constantSheaf V.smallEtaleTopology _).obj M) n ≃+
      ∀ i, compactCohomology (j i) ((constantSheaf ((F.opens i).toScheme).smallEtaleTopology _).obj M) n := by
  refine (F.compactificationCohomology j _ n).trans (AddEquiv.piCongrRight fun i ↦ ?_)
  let H := extensionByZero (j i) R ⋙
    sheafCompose (C i).smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0} (C i).smallEtaleTopology n
  exact (H.mapIso (arithmeticPullbackConstant (ModuleCat.{0} R) (F.opens i).ι M)).addCommGroupIsoToAddEquiv

end DimensionGrowth.EtaleCompactSections.IntegralEtaleComponentFamily
