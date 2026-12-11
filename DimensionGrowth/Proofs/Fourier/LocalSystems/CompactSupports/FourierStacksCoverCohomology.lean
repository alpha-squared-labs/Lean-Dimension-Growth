/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientFrobenius

/-! The constant-cover group in compact Shapiro in the coefficient universe
and the module extension-by-zero convention of Stacks' top-degree theorem. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections EtaleSiteComparison
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {V Y : Scheme.{0}} (j : V ⟶ Y) [IsOpenImmersion j] (R : Type) [CommRing R]
local notation "ML" => ModuleCat.uliftFunctor.{1,0} R
local notation "Mb" => ModuleCat.{1} R
local notation "Ab" => AddCommGrpCat.{1}
local instance (S : Scheme.{0}) : HasSheafify S.smallEtaleTopology Ab :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance (S : Scheme.{0}) : HasExt.{1} (Sheaf S.smallEtaleTopology Ab) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} S.smallEtaleTopology Ab
  have := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} S.smallEtaleTopology Ab
  exact hasExt_of_enoughInjectives.{1} _

/-- Underlying abelian cohomology of the Stacks extension by zero of the
constant module with scalar universe lifted. -/
abbrev fourierStacksConstantCompact (d : ℕ) :=
  Sheaf.H.{1} ((sheafCompose Y.smallEtaleTopology (forget₂ Mb Ab)).obj
    ((Stacks.EtaleCohomology.etaleModuleExtensionByZero.{0,0} R j).obj
      ((constantSheaf V.smallEtaleTopology Mb).obj (ModuleCat.of R (ULift.{1} R))))) d

/-- The compact group of the constant sheaf on the cover agrees with the
large-universe underlying cohomology in the Stacks Ext computation. -/
def fourierStacksConstantCompactEquiv (d : ℕ) :
    compactCohomology j ((constantSheaf V.smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R)) d ≃+
      fourierStacksConstantCompact j R d := by
  have := smallEtaleModuleLiftPreservesSheafification R V
  let F := (constantSheaf V.smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R)
  let C := (constantCommuteCompose V.smallEtaleTopology (ML)).app (ModuleCat.of R R)
  let E := Stacks.EtaleCohomology.etaleModuleExtensionByZero.{0,0} R j
  let e := ((coefficientLiftStacksModuleExtensionByZero j R).app F).symm ≪≫ E.mapIso C
  let H := sheafCompose Y.smallEtaleTopology (forget₂ Mb Ab) ⋙ Sheaf.functorH.{1} Y.smallEtaleTopology d
  exact (smallEtaleClassLift (compactAbelianSheaf j F) d).trans (H.mapIso e).addCommGroupIsoToAddEquiv

end DimensionGrowth
