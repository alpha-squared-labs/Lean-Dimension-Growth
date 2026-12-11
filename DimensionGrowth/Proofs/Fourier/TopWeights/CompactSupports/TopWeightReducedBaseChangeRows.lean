/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightSourcePieceRowComparisons
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightBaseChangedCompactRows
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ThickeningInvariance

/-! Compare the compact rows on a reduced cartesian source with the pullback
of the original compact rows. This applies to the nilradical reduction in
the finite radicial generic smooth model and retains the coefficient arrows. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 140000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits

variable {R : Type} [CommRing R] {Z X Y : Scheme.{0}}
  (j : Z ⟶ X) [IsClosedImmersion j] [Surjective j] (g : X ⟶ Y) [IsSeparated g] [LocallyOfFiniteType g]
  [CompactSpace Z] [QuasiSeparatedSpace Z] [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y] (J : CompactificationOf (Over.mk g)) (L : CompactificationOf (Over.mk (j ≫ g)))
local notation "row" h:arg C:arg i:arg => lowerShriekHomology R (h) (C) (i)
local notation "pull" u:arg => etaleModuleInverseImage.{0,0} R (u)

/-- Removing a nilpotent thickening of the source preserves the whole
compact diagram, with independent compactifications on both sources. -/
def restrictedCompactRow_thickeningIso (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} R X)
    (tors : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D.obj t) = 0) (i : ℤ) :
    restrictedCompactRow j g L D i ≅ D ⋙ row g J i :=
  restrictedCompactRow_closedIso j g J L D tors i ≪≫ Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft D (etaleModuleInverseImageCompDirectImageIsoOfThickening.{0,0} R j) ≪≫ D.rightUnitor) (row g J i)

variable {T S : Scheme.{0}} {p : T ⟶ S} {u : X ⟶ T} {v : Y ⟶ S} (sq : IsPullback u g p v)
    (M : CompactificationOf (Over.mk p))

/-- The reduced pullback source computes the inverse image of the original
compact diagram at every degree, including for a radicial parameter change. -/
def reducedBaseChange_compactRowIso (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} R T)
    (tors : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D.obj t) = 0) (i : ℤ) :
    restrictedCompactRow j g L (D ⋙ pull u) i ≅ (D ⋙ row p M i) ⋙ pull v := by
  have : QuasiCompact g := quasiCompact_of_compactSpace _
  have kill (t : ℕᵒᵖ) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 ((pull u).obj (D.obj t)) = 0 := by
    obtain ⟨m,pos,eq⟩ := tors t
    exact ⟨m,pos,by rw [←(pull u).map_id,←Functor.map_nsmul,eq,Functor.map_zero]⟩
  exact restrictedCompactRow_thickeningIso j g J L (D ⋙ pull u) kill i ≪≫ compactRow_arbitraryBaseChangeIso sq M J D tors i

end DimensionGrowth.Deligne
