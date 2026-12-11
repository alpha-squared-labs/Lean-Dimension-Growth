/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LowerShriekHomologyFiniteDirectImage

/-! Compact direct images at finite maps, with all the transitions of
the input torsion diagram and an arbitrary chosen compactification. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 110000
set_option synthInstance.maxHeartbeats 9000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  etaleModuleDirectImage_preservesFiniteColimits_of_isIntegralHom
variable {R : Type} [CommRing R] {I : Type} [SmallCategory I] {X Y : Scheme.{0}}
    [CompactSpace Y] [QuasiSeparatedSpace Y] (g : X ⟶ Y) [IsFinite g] (J : CompactificationOf (Over.mk g))
local notation "Sh" X:arg => EtaleModules.{0,0} R (X)
local notation "single" S:arg => DerivedCategory.Plus.singleFunctor (Sh S) (0:ℤ)
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (Sh Y) (i)
local notation "push" => etaleModuleDirectImage.{0,0} R g
variable (D : I ⥤ EtaleModules.{0,0} R X) (ht : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D.obj t) = 0)

include ht in
private theorem single_torsion (t : I) : isTorsionPlus.{0,0} R X ((D ⋙ single X).obj t) := by
  obtain ⟨m,h,kill⟩ := ht t
  apply isTorsionPlus_of_nsmul_id_eq_zero _ m h
  change m • 𝟙 ((single X).obj (D.obj t)) = 0
  rw [← (single X).map_id,← Functor.map_nsmul,kill,Functor.map_zero]

include ht in
private def finite_changeCompactification :
    (D ⋙ single X) ⋙ derivedLowerShriek.{0,0} g J R ≅
      (D ⋙ single X) ⋙ derivedLowerShriek g (CompactificationOf.ofProper g) R := by
  have : LocallyOfFiniteType g := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType g).mp ‹IsFinite g›).2
  let P := isTorsionPlus.{0,0} R X
  let S := D ⋙ single X
  let h : ∀ t, P (S.obj t) := single_torsion D ht
  let L := P.lift S h
  let F := derivedLowerShriek.{0,0} g J R
  let F' := derivedLowerShriek.{0,0} g (CompactificationOf.ofProper g) R
  let e : L ⋙ P.ι ≅ S := P.liftCompιIso S h
  let change : P.ι ⋙ F ≅ P.ι ⋙ F' :=
    derivedLowerShriekCompactificationIso g J (CompactificationOf.ofProper g) R
  exact Functor.isoWhiskerRight e.symm F ≪≫ Functor.associator L P.ι F ≪≫
    Functor.isoWhiskerLeft L change ≪≫ (Functor.associator L P.ι F').symm ≪≫
      Functor.isoWhiskerRight e F'

include ht in
/-- A finite map has the single, ordinary direct image complex even
when its compactification was fixed beforehand. -/
def finite_compactSingleIso :
    (D ⋙ single X) ⋙ derivedLowerShriek.{0,0} g J R ≅ (D ⋙ (push)) ⋙ single Y := by
  let d := etaleModuleDerivedDirectImage.{0,0} R g
  let e : (push) ⋙ single Y ≅ (single X) ⋙ d :=
    Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso (push) 0
  exact finite_changeCompactification g J D ht ≪≫
    Functor.isoWhiskerLeft (D ⋙ single X) (derivedLowerShriekOfProperIso R g) ≪≫
      Functor.associator D (single X) d ≪≫ Functor.isoWhiskerLeft D e.symm ≪≫
        (Functor.associator D (push) (single Y)).symm

include ht in
/-- The degree-zero compact row is the original direct-image diagram. -/
def finite_compactRowZeroIso : D ⋙ lowerShriekHomology R g J 0 ≅ D ⋙ (push) := by
  let a : D ⋙ lowerShriekHomology R g J 0 ≅
      ((D ⋙ single X) ⋙ derivedLowerShriek g J R) ⋙ (H 0) :=
    Functor.isoWhiskerLeft D (lowerShriekHomologyIsoSingle R g J 0)
  let b := Functor.isoWhiskerRight (finite_compactSingleIso g J D ht) (H 0)
  let c : ((D ⋙ (push)) ⋙ single Y) ⋙ (H 0) ≅ D ⋙ (push) :=
    Functor.isoWhiskerLeft (D ⋙ (push)) (DerivedCategory.singleFunctorCompHomologyFunctorIso (Sh Y) 0)
  exact a ≪≫ b ≪≫ c

include ht in
/-- All other compact rows vanish at every precision. -/
theorem finite_compactRow_isZero (i : ℤ) (nonzero : i ≠ 0) (t : I) :
    IsZero ((D ⋙ lowerShriekHomology R g J i).obj t) := by
  let e : ((D ⋙ lowerShriekHomology R g J i).obj t) ≅
      (H i).obj ((single Y).obj ((push).obj (D.obj t))) :=
    (lowerShriekHomologyIsoSingle R g J i).app (D.obj t) ≪≫
    (H i).mapIso ((finite_compactSingleIso g J D ht).app t)
  apply IsZero.of_iso _ e
  rcases lt_or_gt_of_ne nonzero with lo | hi
  · exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 i lo
  · exact DerivedCategory.Plus.isZero_homology_of_isLE _ 0 i hi

end DimensionGrowth.Deligne
