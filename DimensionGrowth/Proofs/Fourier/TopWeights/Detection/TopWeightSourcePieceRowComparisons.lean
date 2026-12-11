/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightGeometricRowComparisons
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportTowerExcision

/-! Natural identifications with the actual coefficient diagram on
each complementary source piece, using independent compactifications. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 120000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits

/-- Restrict an integral coefficient diagram to a source piece and take its compact row. -/
@[expose] def restrictedCompactRow {A : Type} [CommRing A] {T W Y : Scheme.{0}} (p : T ⟶ W) (g : W ⟶ Y)
    (L : CompactificationOf (Over.mk (p ≫ g))) (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} A W) (i : ℤ) :
    ℕᵒᵖ ⥤ EtaleModules.{0,0} A Y :=
  (D ⋙ etaleModuleInverseImage.{0,0} A p) ⋙ lowerShriekHomology A (p ≫ g) L i

variable {R : Type} [CommRing R] {T W Y : Scheme.{0}} (j : T ⟶ W) (g : W ⟶ Y)
  [CompactSpace T] [QuasiSeparatedSpace T] [CompactSpace W] [QuasiSeparatedSpace W]
  [CompactSpace Y] [QuasiSeparatedSpace Y] [IsSeparated g] [LocallyOfFiniteType g]
  (J : CompactificationOf (Over.mk g)) (L : CompactificationOf (Over.mk (j ≫ g)))
  (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} R W) (ht : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D.obj t) = 0)

omit [CompactSpace T] [QuasiSeparatedSpace T] [CompactSpace W] [QuasiSeparatedSpace W] in
include ht in
private theorem killedOnSourcePiece (t : ℕᵒᵖ) :
    ∃ m : ℕ, 0 < m ∧ m • 𝟙 ((etaleModuleInverseImage.{0,0} R j).obj (D.obj t)) = 0 := by
  obtain ⟨m,pos,kill⟩ := ht t
  let F := etaleModuleInverseImage.{0,0} R j
  have : F.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨m,pos,by rw [←F.map_id,←Functor.map_nsmul,kill,Functor.map_zero]⟩

include ht in
/-- The compact row of the restriction to the open source agrees with
the ambient compact row of the open part of the coefficient. -/
def restrictedCompactRow_openIso [IsOpenImmersion j] (q : ℤ) :
    restrictedCompactRow j g L D q ≅
      (D ⋙ etaleModuleOpenPart R j) ⋙ lowerShriekHomology R g J q := by
  let ext := etaleModuleExtensionByZero.{0,0} R j
  let res := Functor.isoWhiskerLeft D (etaleModuleInverseImageRestrictionIso.{0,0} R j)
  exact compactRow_openExtensionIso g j J L (D ⋙ etaleModuleInverseImage.{0,0} R j)
    (killedOnSourcePiece j D ht) q ≪≫ Functor.isoWhiskerRight res (ext ⋙ lowerShriekHomology R g J q)

include ht in
/-- The compact row of the restriction to the closed source agrees with
the ambient compact row of the closed part of the coefficient. -/
def restrictedCompactRow_closedIso [IsClosedImmersion j] (q : ℤ) :
    restrictedCompactRow j g L D q ≅
      (D ⋙ etaleModuleClosedPart R j) ⋙ lowerShriekHomology R g J q :=
  compactRow_closedExtensionIso g j J L (D ⋙ etaleModuleInverseImage.{0,0} R j)
    (killedOnSourcePiece j D ht) q

end DimensionGrowth.Deligne
