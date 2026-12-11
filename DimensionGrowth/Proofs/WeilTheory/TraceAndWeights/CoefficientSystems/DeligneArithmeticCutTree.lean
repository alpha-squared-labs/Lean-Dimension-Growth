/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneCutBaseChange
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneOpenClosedCut

/-! Arithmetic open/closed cuts with a specified presentation. The induced
geometric functor agrees under pullback on sheaves and on all their maps. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
namespace DimensionGrowth.Deligne
open EtaleCompactSections
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OpenClosedCut
variable {X Y : Scheme.{0}} (R : Type) [CommRing R]
local notation "Sh(" S ")" => Sheaf (Scheme.smallEtaleTopology S) (ModuleCat R)

/-- Pullback of the prescribed selector commutes with all maps of the
original coefficient system, at every base change. -/
def selectBaseChange (f : Y ⟶ X) (T : OpenClosedCut X)
    {A B : Sh(X) ⥤ Sh(X)} {C D : Sh(Y) ⥤ Sh(Y)}
    (a : A ⋙ arithmeticPullback f (ModuleCat.{0} R) ≅ arithmeticPullback f (ModuleCat.{0} R) ⋙ C)
    (b : B ⋙ arithmeticPullback f (ModuleCat.{0} R) ≅ arithmeticPullback f (ModuleCat.{0} R) ⋙ D) :
    T.select R A B ⋙ arithmeticPullback f (ModuleCat.{0} R) ≅
      arithmeticPullback f (ModuleCat.{0} R) ⋙ (T.pull f).select R C D := by
  induction T with
  | retain => exact a
  | discard => exact b
  | branch O l r hl hr => exact constructibleBranchBaseChange f O R hl hr

end OpenClosedCut
end DimensionGrowth.Deligne
