/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightRelativePostnikovRows
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.InducedCompactification
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LowerShriekHomologyBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompositionIso

/-! The actual compact diagrams of a composite and of its open and closed
pieces, with all transitions retained and independent compactifications. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
variable {R : Type} [CommRing R] {I : Type} [SmallCategory I]
local notation "Sh" X:arg => EtaleModules.{0,0} R (X)
local notation "S" X:arg => DerivedCategory.Plus.singleFunctor (Sh X) (0:ℤ)
local notation "H" X:arg i:arg => DerivedCategory.Plus.homologyFunctor (Sh X) (i)
local notation "φ" f:arg J:arg => derivedLowerShriek.{0,0} (f) (J) R
local notation "h" f:arg J:arg i:arg => lowerShriekHomology R (f) (J) (i)
local notation "tors" D:arg => ∀ t : I, ∃ m : ℕ, 0 < m ∧ m • 𝟙 ((D).obj t) = 0

private abbrev singleTorsionDiagram {X : Scheme.{0}} (D : I ⥤ Sh X) (ht : tors D) :
    I ⥤ (isTorsionPlus.{0,0} R X).FullSubcategory :=
  (isTorsionPlus.{0,0} R X).lift (D ⋙ S X) fun t ↦ by
    obtain ⟨n,pos,kill⟩ := ht t
    apply isTorsionPlus_of_nsmul_id_eq_zero _ n pos
    change n • 𝟙 ((S X).obj (D.obj t)) = 0
    rw [←(S X).map_id,←Functor.map_nsmul,kill,Functor.map_zero]

variable {X W Y : Scheme.{0}} (g : X ⟶ W) (h₀ : W ⟶ Y)
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace W] [QuasiSeparatedSpace W]
    [CompactSpace Y] [QuasiSeparatedSpace Y] [IsSeparated g] [LocallyOfFiniteType g]
    [IsSeparated h₀] [LocallyOfFiniteType h₀]

/-- The cohomology of the two consecutive compact direct images computes
the unfiltered original compact row at every precision. -/
def compactRow_compositionIso (J : CompactificationOf (Over.mk g)) (L : CompactificationOf (Over.mk h₀))
    (M : CompactificationOf (Over.mk (g ≫ h₀))) (D : I ⥤ Sh X) (ht : tors D) (i : ℤ) :
    D ⋙ h (g ≫ h₀) M i ≅ (D ⋙ S X ⋙ φ g J) ⋙ φ h₀ L ⋙ H Y i :=
  Functor.isoWhiskerLeft D (lowerShriekHomologyIsoSingle R _ M i) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (singleTorsionDiagram D ht)
      (derivedLowerShriekCompIso R g h₀ J L M)) (H Y i)

/-- The row on the open piece equals the row on the ambient scheme of
extension by zero from that piece, for every torsion precision. -/
def compactRow_openExtensionIso (u : X ⟶ W) [IsOpenImmersion u]
    (J : CompactificationOf (Over.mk h₀)) (L : CompactificationOf (Over.mk (u ≫ h₀)))
    (D : I ⥤ Sh X) (ht : tors D) (i : ℤ) :
    D ⋙ h (u ≫ h₀) L i ≅ (D ⋙ etaleModuleExtensionByZero.{0,0} R u) ⋙ h h₀ J i := by
  let E := etaleModuleExtensionByZero.{0,0} R u
  have : QuasiCompact (u ≫ h₀) := quasiCompact_of_compactSpace _
  let a := Functor.isoWhiskerLeft (singleTorsionDiagram D ht)
    (derivedLowerShriekCompactificationIso (u ≫ h₀) L (J.restrictOpen u) R)
  let b := Functor.isoWhiskerLeft (D ⋙ S X) (derivedLowerShriekRestrictOpenIso R J u)
  let c := Functor.isoWhiskerLeft D (Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso E 0)
  exact Functor.isoWhiskerLeft D (lowerShriekHomologyIsoSingle R _ L i) ≪≫
    Functor.isoWhiskerRight (a ≪≫ b ≪≫ Functor.isoWhiskerRight c.symm (φ h₀ J)) (H Y i) ≪≫
    Functor.isoWhiskerLeft (D ⋙ E) (lowerShriekHomologyIsoSingle R h₀ J i).symm

/-- The row on a closed piece equals the row of the direct image of the
coefficient sheaf from that piece. -/
def compactRow_closedExtensionIso (z : X ⟶ W) [IsClosedImmersion z]
    (J : CompactificationOf (Over.mk h₀)) (L : CompactificationOf (Over.mk (z ≫ h₀)))
    (D : I ⥤ Sh X) (ht : tors D) (i : ℤ) :
    D ⋙ h (z ≫ h₀) L i ≅ (D ⋙ etaleModuleDirectImage.{0,0} R z) ⋙ h h₀ J i := by
  have : LocallyOfFiniteType z := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType z).mp inferInstance).2
  have : LocallyOfFiniteType (z ≫ h₀) := MorphismProperty.comp_mem _ _ _ ‹LocallyOfFiniteType z› ‹LocallyOfFiniteType h₀›
  let E := etaleModuleDirectImage.{0,0} R z
  have : QuasiCompact h₀ := quasiCompact_of_compactSpace _
  have : QuasiCompact (z ≫ h₀) := quasiCompact_of_compactSpace _
  let a := Functor.isoWhiskerLeft (singleTorsionDiagram D ht)
    (derivedLowerShriekCompactificationIso (z ≫ h₀) L (J.restrictClosed z) R)
  let b := Functor.isoWhiskerLeft (D ⋙ S X) (derivedLowerShriekRestrictClosedIso R J z)
  let c := Functor.isoWhiskerLeft D (Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso E 0)
  exact Functor.isoWhiskerLeft D (lowerShriekHomologyIsoSingle R _ L i) ≪≫
    Functor.isoWhiskerRight (a ≪≫ b ≪≫ Functor.isoWhiskerRight c.symm (φ h₀ J)) (H Y i) ≪≫
    Functor.isoWhiskerLeft (D ⋙ E) (lowerShriekHomologyIsoSingle R h₀ J i).symm

end DimensionGrowth.Deligne
