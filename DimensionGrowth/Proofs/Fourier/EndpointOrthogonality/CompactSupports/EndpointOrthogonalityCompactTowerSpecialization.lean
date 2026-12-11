/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactModuleDiagram

/-! Descent of a comparison between derived compact towers to the integral
inverse limits and their specified character specializations. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {R : Type} [CommRing R] {X Y : Scheme.{0}}
  {f : X ⟶ Spec (.of k)} [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  {g : Y ⟶ Spec (.of k)} [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
  (j : CompactificationOf (Over.mk f)) (l : CompactificationOf (Over.mk g))
  {J : Type*} [Category* J] (D : J ⥤ ModSheaf X R) (T : J ⥤ ModSheaf Y R) (a b : ℕ)
local notation "Cs" u:arg d:arg => fourierCompactModuleFunctor u R d
local notation "Cg" h:arg c:arg d:arg => compactlySupportedCohomologyGroup.{0,0} k h c R (d : ℤ)
local notation "L" => ModuleCat.uliftFunctor.{1,0} R

/-- A comparison for two derived compact towers over the same ring gives
a comparison for the original small module diagrams, even in different degrees. -/
@[no_expose] def compactTowerOfDerived
    (e : D ⋙ liftedSingle R X ⋙ (Cg f j a) ≅ T ⋙ liftedSingle R Y ⋙ (Cg g l b)) :
    D ⋙ (Cs j.immersion a) ≅ T ⋙ (Cs l.immersion b) := by
  apply Functor.fullyFaithfulCancelRight (L)
  exact Functor.associator D _ (L) ≪≫
    Functor.isoWhiskerLeft D (compactModuleComparison R k f j a) ≪≫ e ≪≫
    Functor.isoWhiskerLeft T (compactModuleComparison R k g l b).symm ≪≫
    (Functor.associator T _ (L)).symm

/-- The two original compact modules after inverse limit and extension
of scalars. Only the finite levels need belong to the torsion category. -/
@[no_expose] def compactSpecializationOfDerived [HasLimitsOfShape J (ModuleCat.{0} R)]
    {K : Type} [CommRing K] (χ : R →+* K)
    (e : D ⋙ liftedSingle R X ⋙ (Cg f j a) ≅ T ⋙ liftedSingle R Y ⋙ (Cg g l b)) :
    (ModuleCat.extendScalars.{0,0,0} χ).obj (limit (D ⋙ (Cs j.immersion a))) ≅
      (ModuleCat.extendScalars.{0,0,0} χ).obj (limit (T ⋙ (Cs l.immersion b))) :=
  (ModuleCat.extendScalars χ).mapIso (lim.mapIso (compactTowerOfDerived j l D T a b e))

end DimensionGrowth.EndpointOrthogonality
