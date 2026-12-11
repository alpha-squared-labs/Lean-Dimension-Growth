/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityExactSingleNaturality
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactModuleExt
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleStacksDerivedExtension
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyZero
public import StacksFrontier.Homology.DerivedIndexing.Basic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedDirectImageComposition

/-! The compact cohomology groups of the small site and the derived groups
of Tag 0GJZ agree naturally in every coefficient map. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections Stacks.Frobenius
namespace DimensionGrowth.EndpointOrthogonality
open EtaleSiteComparison EtaleCompactSections

attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] (k : Type) [Field k] {X : Scheme.{0}}
  (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f))

local notation "Sh" => EtaleModules.{0,0} R X
local notation "Big" => ModuleCat.{1} R
local notation "U" => forget₂ (Big) AddCommGrpCat.{1}
local notation "E" => etaleModuleExtensionByZero.{0,0} R j.immersion
local notation "S" Z:arg => DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} R Z) 0
local notation "G" Z:arg => etaleModuleGlobalSections.{0,0} R Z
local notation "ExtF" n:arg => extFunctorObj (constantModuleSheaf R j.space.smallEtaleTopology) n

local instance compactDerivedSectionsLimits : HasLimitsOfSize.{1,1} (ModuleCat.{1} R) := ModuleCat.hasLimitsOfSize.{1,1,1,0}

/-- In module coordinates the compact group of a degree-zero sheaf is
the ordinary derived module of sections of its extension by zero. -/
@[no_expose] def compactDerivedSections (n : ℕ) :
    (S X) ⋙ compactlySupportedCohomologyGroup.{0,0} k f j R (n : ℤ) ≅
      (E) ⋙ (G j.space).rightDerived n := by
  let p := etaleModuleDirectImage.{0,0} R j.toBase
  let b := Spec (.of k)
  let H := DerivedCategory.Plus.homologyFunctor (Big) (n : ℤ)
  have : (E).Additive := etaleModuleExtensionByZero_additive.{0,0} R j.immersion
  have : (E).PreservesHomology := stacksModuleExtensionPreservesHomology j.immersion R
  have : PreservesFiniteLimits (E) := Functor.preservesFiniteLimits_of_preservesHomology (E)
  have : PreservesFiniteColimits (E) := Functor.preservesFiniteColimits_of_preservesHomology (E)
  let a := exactDerivedSingle (E)
  let c := (rightDerivedFunctorPlusCompIsoOfIso p (G b) (G j.space)
    (etaleModuleGlobalSectionsDirectImageIso j.toBase R)).symm
  let t := Functor.isoWhiskerRight a (p.rightDerivedFunctorPlus ⋙ (G b).rightDerivedFunctorPlus ⋙ H)
  let u := Functor.isoWhiskerLeft ((E) ⋙ (S j.space)) (Functor.isoWhiskerRight c H)
  let v := Functor.isoWhiskerLeft (E) (Stacks.DerivedIndexing.rightDerivedIso (G j.space) n).symm
  exact t ≪≫ u ≪≫ v

/-- Module Ext computes the whole functor of compactly supported groups
on degree-zero sheaves over the chosen compactification. -/
@[no_expose] def compactDerivedExt (n : ℕ) :
    (S X) ⋙ compactlySupportedCohomologyGroup.{0,0} k f j R (n : ℤ) ⋙ (U) ≅
      (E) ⋙ (ExtF n) :=
  Functor.isoWhiskerRight (compactDerivedSections R k f j n) (U) ≪≫
    Functor.isoWhiskerLeft (E) (extConstantModuleSheafIsoRightDerived R j.space.smallEtaleTopology n).symm

local notation "L" => sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} R)

/-- Coordinates on the original compact group in the derived compact functor. -/
@[no_expose] def compactDerivedCoordinates (n : ℕ)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) :
    compactCohomology j.immersion F n ≃+
      ((compactlySupportedCohomologyGroup.{0,0} k f j R (n : ℤ)).obj ((S X).obj ((L).obj F))) :=
  (compactCohomologyModuleExt j.immersion R F n).trans
    (((compactDerivedExt R k f j n).symm.app ((L).obj F)).addCommGroupIsoToAddEquiv)

set_option maxHeartbeats 650000 in
omit [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] in
theorem compactDerivedCoordinates_naturality (n : ℕ)
    {F F' : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)} (h : F ⟶ F')
    (x : compactCohomology j.immersion F n) :
    compactDerivedCoordinates R k f j n F'
      (Sheaf.H.map ((sheafCompose j.space.smallEtaleTopology
        (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).map ((extensionByZero j.immersion R).map h)) n x) =
    (compactlySupportedCohomologyGroup.{0,0} k f j R (n : ℤ)).map ((S X).map ((L).map h))
      (compactDerivedCoordinates R k f j n F x) := by
  change (compactDerivedExt R k f j n).inv.app _ (compactCohomologyModuleExt _ R _ n _) = _
  refine (congrArg (fun y ↦ (compactDerivedExt R k f j n).inv.app ((L).obj F') y)
    (compactCohomologyModuleExt_naturality j.immersion R h n x)).trans ?_
  let e := (compactDerivedExt R k f j n).inv
  let y := compactCohomologyModuleExt j.immersion R F n x
  have comm := congrArg (fun u ↦ u.hom) (e.naturality ((L).map h))
  exact DFunLike.congr_fun comm y

end DimensionGrowth.EndpointOrthogonality
