/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalOpenLayers

/-! The binary rows of an actual projected cell after an arbitrary further
base change, with a freely chosen compactification at the first stage. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {Λ : Type} [CommRing Λ] [Finite Λ]
    {X Z W Y V : Scheme.{0}} {π : X ⟶ Z} (J : CompactificationOf (Over.mk π))
    {t : W ⟶ X} {g : W ⟶ Y} {v : Y ⟶ Z} (square : IsPullback t g π v)
    (j : CompactificationOf (Over.mk g)) (l : V ⟶ Y)
    [CompactSpace V] [QuasiSeparatedSpace V] [IsSeparated g] [LocallyOfFiniteType g] [QuasiCompact g]
local notation "I" s:arg => etaleModuleInverseImage.{0,0} Λ s
local notation "w" => pullback.fst g l
local notation "f" => pullback.snd g l
local notation "outer" => (IsPullback.of_hasPullback g l).paste_horiz square

/-- The source is the original compact row specialized directly to the
new base. The target is the inverse image of the intermediate compact
row. Both use the same original coefficient, including on a closed base. -/
def originalCell_baseChangeRowIso {v' : V ⟶ Z} (eq : l ≫ v = v') (M : EtaleModules.{0,0} Λ X) (i : ℤ) :
    PhasePair.relativeCompactCohomology Λ (f) (J.baseChange (show IsPullback (w ≫ t) (f) π v' from eq ▸ (outer))) ((I (w ≫ t)).obj M) i ≅
      (I l).obj (PhasePair.relativeCompactCohomology Λ g j ((I t).obj M) i) := by
  subst v'
  let sq : IsPullback (w) (f) g l := IsPullback.of_hasPullback g l
  let K := (DerivedCategory.Plus.singleFunctor _ 0).obj ((I (w ≫ t)).obj M)
  let cmp := derivedLowerShriekCompactificationIsoUniv (f) (J.baseChange (outer)) (j.baseChange sq) Λ
  let H := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ V) i
  let Φ := DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLowerShriek.{0,0} (f) (j.baseChange sq) Λ ⋙ H
  exact H.mapIso (cmp.app ⟨K,isTorsionPlus_of_finite Λ _ K⟩) ≪≫
    Φ.mapIso (etaleModuleInverseImageCompObjIso Λ (w) t M) ≪≫
    PhasePair.relativeCompactBaseChangeIso Λ j sq ((I t).obj M) i
end DimensionGrowth.Fourier
