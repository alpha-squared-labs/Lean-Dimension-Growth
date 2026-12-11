/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightBaseChangedCompactRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightSourcePieceRowComparisons

/-! Base change for a compact row whose coefficient diagram was itself
restricted to a source piece. Both cartesian squares retain all transitions. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 170000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
variable {R : Type} [CommRing R]
local notation "pull" j:arg => etaleModuleInverseImage.{0,0} R (j)

/-- Two paths round a commutative square yield isomorphic double inverse
images of the entire coefficient-order diagram. -/
def inverseImageTower_squareIso {X Y Z W : Scheme.{0}} (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} R X)
    (g : Y ⟶ X) (j : W ⟶ Y) (u : Z ⟶ X) (h : W ⟶ Z) (eq : j ≫ g = h ≫ u) :
    (D ⋙ pull g) ⋙ pull j ≅ (D ⋙ pull u) ⋙ pull h :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft D ((etaleModuleInverseImageCompIso R j g).symm ≪≫
    eqToIso (congrArg (etaleModuleInverseImage.{0,0} R) eq) ≪≫ etaleModuleInverseImageCompIso R h u) ≪≫ (Functor.associator _ _ _).symm

/-- Compute one compact row on the base change of a prescribed source
piece, with independent choices of compactifications upstairs and downstairs. -/
def restrictedCompactRow_baseChangeIso {Z X S Z' X' S' : Scheme.{0}} {r : Z ⟶ X} {g : X ⟶ S}
    {r' : Z' ⟶ X'} {g' : X' ⟶ S'} {w : Z' ⟶ Z} {b : X' ⟶ X} {j : S' ⟶ S}
    (u : IsPullback w r' r b) (v : IsPullback b g' g j)
    [CompactSpace S'] [QuasiSeparatedSpace S'] [IsSeparated (r' ≫ g')] [LocallyOfFiniteType (r' ≫ g')] [QuasiCompact (r' ≫ g')]
    (L : CompactificationOf (Over.mk (r ≫ g))) (L' : CompactificationOf (Over.mk (r' ≫ g')))
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} R X) (tors : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D.obj t) = 0) (i : ℤ) :
    restrictedCompactRow r' g' L' (D ⋙ pull b) i ≅ restrictedCompactRow r g L D i ⋙ pull j := by
  have kill (t : ℕᵒᵖ) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 ((pull r).obj (D.obj t)) = 0 := by
    obtain ⟨m,pos,eq⟩ := tors t
    exact ⟨m,pos,by rw [←(pull r).map_id,←Functor.map_nsmul,eq,Functor.map_zero]⟩
  let e := inverseImageTower_squareIso D b r' r w u.w.symm
  exact Functor.isoWhiskerRight e (lowerShriekHomology R (r' ≫ g') L' i) ≪≫
    compactRow_arbitraryBaseChangeIso (u.paste_vert v) L L' (D ⋙ pull r) kill i

end DimensionGrowth.Deligne
