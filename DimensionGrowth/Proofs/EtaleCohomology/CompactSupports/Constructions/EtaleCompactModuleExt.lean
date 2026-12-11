/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleModulePullbackDeck

/-! Comparison of compact cohomology on the project's small étale site
with module Ext on a compactification, for arbitrary coefficient sheaves. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian

namespace DimensionGrowth.EtaleSiteComparison

open EtaleCompactSections Stacks.Cohomology.GlobalSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] (R : Type) [CommRing R]
local notation "liftM" => ModuleCat.uliftFunctor.{1,0} R
local notation "underlying" => forget₂ (ModuleCat.{1} R) AddCommGrpCat.{1}
local notation "stacksExtension" => Stacks.EtaleCohomology.etaleModuleExtensionByZero.{0,0} R j

local instance (S : Scheme.{0}) : HasExt.{1} (Sheaf S.smallEtaleTopology (ModuleCat.{1} R)) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} S.smallEtaleTopology (ModuleCat.{1} R)
  have := Stacks.EtaleCohomology.etaleModules_enoughInjectives.{0,0} R S
  exact hasExt_of_enoughInjectives.{1} _

local instance (S : Scheme.{0}) : HasSheafify S.smallEtaleTopology AddCommGrpCat.{1} :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _

local instance (S : Scheme.{0}) : HasExt.{1} (Sheaf S.smallEtaleTopology AddCommGrpCat.{1}) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} S.smallEtaleTopology AddCommGrpCat.{1}
  have := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} S.smallEtaleTopology AddCommGrpCat.{1}
  exact hasExt_of_enoughInjectives.{1} _

/-- In the larger coefficient universe, extension by zero followed by module
Ext out of the constant sheaf computes the lifted compact cohomology functor. -/
def compactModuleExtIso (n : ℕ) :
    (sheafCompose X.smallEtaleTopology liftM ⋙ stacksExtension) ⋙
      extFunctorObj (constantModuleSheaf R Y.smallEtaleTopology) n ≅
    (extensionByZero j R ⋙ sheafCompose Y.smallEtaleTopology liftM) ⋙
      (sheafCompose Y.smallEtaleTopology underlying ⋙ Sheaf.functorH.{1} Y.smallEtaleTopology n) :=
  Functor.isoWhiskerLeft _ (fourierStacksUnderlyingExtIso Y R n) ≪≫
    Functor.isoWhiskerRight (coefficientLiftStacksModuleExtensionByZero j R) _

/-- A compact cohomology class with coefficients in any small module sheaf
on the open corresponds to a module Ext class on the chosen compactification. -/
def compactCohomologyModuleExt (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (n : ℕ) :
    compactCohomology j F n ≃+
      Ext.{1} (constantModuleSheaf R Y.smallEtaleTopology)
        ((stacksExtension).obj ((sheafCompose X.smallEtaleTopology liftM).obj F)) n :=
  (smallEtaleClassLift (compactAbelianSheaf j F) n).trans
    (((compactModuleExtIso j R n).symm.app F).addCommGroupIsoToAddEquiv)

/-- The comparison on the original small cohomology groups takes a map of
coefficient sheaves to the induced map in the second argument of Ext. -/
theorem compactCohomologyModuleExt_naturality
    {F G : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)} (h : F ⟶ G) (n : ℕ)
    (x : compactCohomology j F n) :
    compactCohomologyModuleExt j R G n
      (Sheaf.H.map ((sheafCompose Y.smallEtaleTopology
        (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).map ((extensionByZero j R).map h)) n x) =
    (extFunctorObj (constantModuleSheaf R Y.smallEtaleTopology) n).map
      ((stacksExtension).map ((sheafCompose X.smallEtaleTopology liftM).map h))
      (compactCohomologyModuleExt j R F n x) := by
  let u := (sheafCompose Y.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).map
    ((extensionByZero j R).map h)
  have := (smallEtaleCoefficientLiftProperties Y).1
  have := (smallEtaleCoefficientLiftProperties Y).2
  change (compactModuleExtIso j R n).inv.app G (smallEtaleClassLift _ n (Sheaf.H.map u n x)) = _
  rw [show smallEtaleClassLift _ n (Sheaf.H.map u n x) = _ from
    coefficientLift_map.{0,1} _ u n x]
  exact DFunLike.congr_fun (congrArg (fun g => g.hom) ((compactModuleExtIso j R n).inv.naturality h))
    (smallEtaleClassLift _ n x)

open Stacks.EtaleCohomology Stacks.Frobenius

/-- On the geometric fibre use the inverse image of the actual extension
by zero of the lifted module sheaf. -/
abbrev geometricCompactModule {T : Scheme.{0}} (f : T ⟶ Y) :=
  sheafCompose X.smallEtaleTopology liftM ⋙ stacksExtension ⋙ etaleModuleInverseImage.{0,0} R f

/-- Lifting the original compact coefficient sheaf after arithmetic
pullback recovers the underlying sheaf of the Stacks module inverse
image of the extension by zero, naturally in the sheaf on the open. -/
@[no_expose] def geometricCompactCoefficientComparison {T : Scheme.{0}} (f : T ⟶ Y) :
    (extensionByZero j R ⋙ sheafCompose Y.smallEtaleTopology
      (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})) ⋙
      arithmeticPullback f AddCommGrpCat.{0} ⋙
        sheafCompose T.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0} ≅
    geometricCompactModule j R f ⋙ sheafCompose T.smallEtaleTopology underlying := by
  let P := arithmeticPullback f AddCommGrpCat.{1}
  let U := sheafCompose Y.smallEtaleTopology underlying
  let L := sheafCompose X.smallEtaleTopology liftM
  let E := extensionByZero j R ⋙ sheafCompose Y.smallEtaleTopology
    (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})
  exact Functor.isoWhiskerLeft E (coefficientLiftArithmeticPullback f).symm ≪≫
    Functor.isoWhiskerRight (coefficientLiftStacksModuleExtensionByZero j R).symm (U ⋙ P) ≪≫
    Functor.isoWhiskerLeft (L ⋙ stacksExtension)
      (moduleArithmeticPullbackForget R f)

/-- The coefficient comparison at a single arithmetic sheaf. -/
abbrev geometricCompactCoefficientIso {T : Scheme.{0}} (f : T ⟶ Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) :=
  (geometricCompactCoefficientComparison j R f).app F

/-- In arithmetic inverse-image coordinates, the comparison has three
factors: change of universe, the identification of extensions by zero,
and forgetting the module structure. -/
theorem geometricCompactCoefficientIso_factor {T : Scheme.{0}} (f : T ⟶ Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) :
    (geometricCompactCoefficientIso j R f F).hom =
    (coefficientLiftArithmeticPullback f).inv.app (compactAbelianSheaf j F) ≫
      (arithmeticPullback f AddCommGrpCat.{1}).map
        ((sheafCompose Y.smallEtaleTopology underlying).map
          ((coefficientLiftStacksModuleExtensionByZero j R).inv.app F)) ≫
      (moduleArithmeticPullbackForget R f).hom.app _ := by
  rfl

/-- After any base change, including passage to the geometric fibre, the
project group computes Ext of the actual inverse image of the Stacks
extension by zero. The coefficient sheaf may have ramification at the boundary. -/
@[no_expose] def geometricCompactModuleExt {T : Scheme.{0}} (f : T ⟶ Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (n : ℕ) :
    ((arithmeticPullback f AddCommGrpCat.{0}).obj (compactAbelianSheaf j F)).H.{0} n ≃+
      Ext.{1} (constantModuleSheaf R T.smallEtaleTopology)
        ((etaleModuleInverseImage.{0,0} R f).obj
          ((stacksExtension).obj ((sheafCompose X.smallEtaleTopology liftM).obj F))) n :=
  (smallEtaleClassLift _ n).trans
    (((Sheaf.functorH.{1} T.smallEtaleTopology n).mapIso (geometricCompactCoefficientIso j R f F) ≪≫
      (fourierStacksUnderlyingExtIso T R n).symm.app _).addCommGroupIsoToAddEquiv)

/-- Forgetting the module structure of the comparison class recovers the
original class after change of coefficient universe and coefficient sheaf. -/
theorem geometricCompactModuleExt_apply {T : Scheme.{0}} (f : T ⟶ Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (n : ℕ)
    (x : ((arithmeticPullback f AddCommGrpCat.{0}).obj (compactAbelianSheaf j F)).H.{0} n) :
    (fourierStacksUnderlyingExtIso T R n).hom.app _ (geometricCompactModuleExt j R f F n x) =
      Sheaf.H.map (geometricCompactCoefficientIso j R f F).hom n (smallEtaleClassLift _ n x) := by
  change (fourierStacksUnderlyingExtIso T R n).hom.app _
    ((fourierStacksUnderlyingExtIso T R n).inv.app _ _) = _
  let y := Sheaf.H.map (geometricCompactCoefficientIso j R f F).hom n (smallEtaleClassLift _ n x)
  exact ConcreteCategory.congr_hom
    ((fourierStacksUnderlyingExtIso T R n).inv_hom_id_app ((geometricCompactModule j R f).obj F)) y

end DimensionGrowth.EtaleSiteComparison
