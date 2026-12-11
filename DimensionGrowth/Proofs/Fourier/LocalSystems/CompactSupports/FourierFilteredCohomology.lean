/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FilteredColimitsOfEtaleCohomology
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparison

/-! Stacks 03Q5 in the Ext and coefficient universes of the affine
vanishing input to `Claim.fourierSupport`. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "Ab₁" => AddCommGrpCat.{1}
variable (X : Scheme.{0}) [CompactSpace X] [QuasiSeparatedSpace X]
local notation "J" => X.smallEtaleTopology

local instance fourierFilteredCohomologyHasExt : HasExt.{1} (Sheaf (J) Ab₁) := by
  have := Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse X
  exact IsGrothendieckAbelian.hasExt _

/-- Vanishing in one degree passes to any filtered colimit on the
actual small étale site of a quasi-compact quasi-separated scheme. -/
theorem fourierFilteredCohomology_vanish {I : Type 1} [SmallCategory I] [IsFiltered I]
    {D : I ⥤ Sheaf (J) Ab₁} {c : Cocone D} (hc : IsColimit c) (q : ℕ)
    (van : ∀ i, Subsingleton (Sheaf.H.{1} (D.obj i) q)) :
    Subsingleton (Sheaf.H.{1} c.pt q) := by
  let H := Sheaf.functorH.{1,1,0,1} (J) q
  have := Stacks.Cohomology.GlobalSections.additive_Γ.{1,0,1} (J)
  have : IsIso (colimit.post D ((Sheaf.Γ (J) Ab₁).rightDerived q)) :=
    Stacks.EtaleCohomology.isIso_colimit_post_rightDerived_Γ_smallEtale.{1,0} X q D
  have : IsIso (colimit.post D H) := Stacks.Cohomology.isIso_colimit_post_of_natIso D _ _
    (Stacks.Cohomology.GlobalSections.rightDerivedΓIsoFunctorH.{1,0,1} (J) q)
  have := preservesColimit_of_isIso_post H D
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨i,y,hy⟩ := Concrete.isColimit_exists_rep _ (isColimitOfPreserves H hc) x
  exact hy.symm.trans ((congrArg _ ((van i).elim y 0)).trans (map_zero _))

end DimensionGrowth
