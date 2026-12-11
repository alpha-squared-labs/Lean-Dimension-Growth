/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightGeometricRowComparisons

/-! Torsion diagrams on an arbitrary parameter chart can be compared
with the native compact rows, using independent compactifications at
each step of a cartesian tower. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 220000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
variable {R : Type} [CommRing R] {I : Type} [SmallCategory I]
variable {X Y X' Y' : Scheme.{0}} {p : X ⟶ Y} {p' : X' ⟶ Y'} {v : Y' ⟶ Y} {u : X' ⟶ X}

/-- Comparison of the native compact diagram on the pullback with the
restriction of the original diagram, with all transitions included. -/
@[expose] def compactRow_arbitraryBaseChangeIso
    (sq : IsPullback u p' p v) (L : CompactificationOf (Over.mk p))
    [CompactSpace Y'] [QuasiSeparatedSpace Y'] [IsSeparated p'] [LocallyOfFiniteType p'] [QuasiCompact p']
    (L' : CompactificationOf (Over.mk p')) (D : I ⥤ EtaleModules.{0,0} R X)
    (ht : ∀ t : I, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D.obj t) = 0) (i : ℤ) :
    (D ⋙ etaleModuleInverseImage.{0,0} R u) ⋙ lowerShriekHomology R p' L' i ≅
      (D ⋙ lowerShriekHomology R p L i) ⋙ etaleModuleInverseImage.{0,0} R v := by
  let P : ObjectProperty (EtaleModules.{0,0} R X) := fun F ↦ ∃ m : ℕ, 0 < m ∧ m • 𝟙 F = 0
  exact Functor.isoWhiskerLeft (P.lift D ht)
    (lowerShriekHomologyBaseChangeIso R sq L L' P (fun _ h ↦ h) i)

variable {S S' : Scheme.{0}} {g : Y ⟶ S} {g' : Y' ⟶ S'} {w : S' ⟶ S}

/-- A cartesian base change of the full iterated cohomology row is its
native iterated row on the new chart. -/
@[expose] def compactRows_iteratedBaseChangeIso
    (sq : IsPullback u p' p v) (L : CompactificationOf (Over.mk p))
    [CompactSpace Y'] [QuasiSeparatedSpace Y'] [IsSeparated p'] [LocallyOfFiniteType p'] [QuasiCompact p']
    (L' : CompactificationOf (Over.mk p')) (D : I ⥤ EtaleModules.{0,0} R X)
    (ht : ∀ t : I, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D.obj t) = 0)
    (sq' : IsPullback v g' g w) (J : CompactificationOf (Over.mk g))
    [CompactSpace S'] [QuasiSeparatedSpace S'] [IsSeparated g'] [LocallyOfFiniteType g'] [QuasiCompact g']
    (J' : CompactificationOf (Over.mk g')) (b a : ℤ) :
    (((D ⋙ etaleModuleInverseImage.{0,0} R u) ⋙ lowerShriekHomology R p' L' b) ⋙ lowerShriekHomology R g' J' a) ≅
      ((D ⋙ lowerShriekHomology R p L b) ⋙ lowerShriekHomology R g J a) ⋙ etaleModuleInverseImage.{0,0} R w := by
  let H := lowerShriekHomology R p L b
  have ht' (t : I) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 (H.obj (D.obj t)) = 0 := by
    obtain ⟨m,pos,kill⟩ := ht t
    exact ⟨m,pos,by rw [←H.map_id,←Functor.map_nsmul,kill,Functor.map_zero]⟩
  exact Functor.isoWhiskerRight (compactRow_arbitraryBaseChangeIso sq L L' D ht b) (lowerShriekHomology R g' J' a) ≪≫
    compactRow_arbitraryBaseChangeIso sq' J J' (D ⋙ H) ht' a

end DimensionGrowth.Deligne
