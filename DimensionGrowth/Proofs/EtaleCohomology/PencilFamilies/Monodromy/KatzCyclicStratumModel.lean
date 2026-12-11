/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzPencilLisseBaseChange

/-! The cyclic reference sheaf used to stratify a base-changed proper pencil. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Katz
attribute [local instance] moduleCat_hasLimitsOfSize
variable {X Y : Scheme.{0}} (f : X ⟶ Y) (m i : ℕ)

@[expose] def cyclicProperLevel : EtaleModules.{0,0} (ZMod m) Y :=
  ((etaleModuleDirectImage.{0,0} (ZMod m) f).rightDerived i).obj
    ((constantSheaf X.smallEtaleTopology (ModuleCat.{1} (ZMod m))).obj (ModuleCat.of (ZMod m) (ULift.{1} (ZMod m))))

def cyclicProperLevel_baseChange [IsProper f] [NeZero m] {Z : Scheme.{0}} (g : Z ⟶ Y) :
    (etaleModuleInverseImage.{0,0} (ZMod m) g).obj (cyclicProperLevel f m i) ≅
      cyclicProperLevel (pullback.snd f g) m i :=
  cyclicProperBaseChangeIso f g _ _ (IsPullback.of_hasPullback _ _) m i

end DimensionGrowth.Katz
