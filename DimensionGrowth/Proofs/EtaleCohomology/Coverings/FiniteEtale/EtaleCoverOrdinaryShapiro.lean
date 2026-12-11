/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteCoverDirectImage
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePullbackLocallyConstant

/-! Ordinary cohomology of the direct image of an abelian sheaf from
an étale cover split by a finite family of sections. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
attribute [local instance] ArtinSchreierTwist.sliceDense ArtinSchreierTwist.sliceSheafify
set_option quotPrecheck false
local notation "Ab" => AddCommGrpCat.{0}
variable {S : Scheme.{0}} (V : S.Etale) {T : S.Etale} {I : Type} (sheet : I → (T ⟶ V))
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev schemeCoverRestriction := S.smallEtaleTopology.overPullback Ab V ⋙ (sliceSheafEquiv Ab V).functor
abbrev schemeCoverDirectImage := (sliceSheafEquiv Ab V).inverse ⋙ coverDirectImage Ab V

def schemeCoverAdjunction : schemeCoverRestriction V ⊣ schemeCoverDirectImage V :=
  (coverRestrictionAdjunction Ab V).comp (sliceSheafEquiv Ab V).toAdjunction

def schemeCoverConstant (Z : Ab) :
    (schemeCoverRestriction V).obj ((constantSheaf S.smallEtaleTopology Ab).obj Z) ≅
      (constantSheaf V.left.smallEtaleTopology Ab).obj Z :=
  (arithmeticPullbackOver Ab V _).symm ≪≫ arithmeticPullbackConstant Ab V.hom Z

def coverExtSourceIso {C : Type*} [Category* C] [Abelian C] [HasExt.{0} C]
    {X Y : C} (e : X ≅ Y) (G : C) (n : ℕ) : Abelian.Ext.{0} X G n ≃+ Abelian.Ext.{0} Y G n :=
  (((Abelian.extFunctor.{0} n).mapIso e.op).app G).symm.addCommGroupIsoToAddEquiv

/-- Ordinary small étale Shapiro for the covering scheme. The sheaf is
first viewed on the localized site via its equivalence with the small
étale site of V. This comparison applies in every cohomological degree. -/
def coverOrdinaryShapiro [Finite I] (surj : Function.Surjective T.hom)
    (enum : enumeratesCoverSheets V sheet) (G : Sheaf V.left.smallEtaleTopology Ab) (n : ℕ) :
    Sheaf.H.{0} ((coverDirectImage Ab V).obj ((sliceSheafEquiv Ab V).inverse.obj G)) n ≃+ Sheaf.H.{0} G n := by
  let adj := schemeCoverAdjunction V
  have : PreservesColimitsOfSize.{0,0} (schemeCoverRestriction V) := adj.leftAdjoint_preservesColimits
  have : PreservesLimitsOfSize.{0,0} (schemeCoverDirectImage V) := adj.rightAdjoint_preservesLimits
  have : PreservesFiniteColimits (coverDirectImage Ab V) := coverDirectImage_preservesFiniteColimits V sheet surj enum
  have : PreservesFiniteColimits (schemeCoverDirectImage V) :=
    inferInstanceAs (PreservesFiniteColimits ((sliceSheafEquiv Ab V).inverse ⋙ coverDirectImage Ab V))
  have : (schemeCoverRestriction V).Additive := ⟨rfl⟩
  have : (schemeCoverDirectImage V).Additive := ⟨rfl⟩
  have : PreservesLimitsOfSize.{0,0} (sliceSheafEquiv Ab V).functor :=
    (sliceSheafEquiv Ab V).symm.toAdjunction.rightAdjoint_preservesLimits
  have : PreservesFiniteLimits (schemeCoverRestriction V) :=
    inferInstanceAs (PreservesFiniteLimits (S.smallEtaleTopology.overPullback Ab V ⋙ (sliceSheafEquiv Ab V).functor))
  let Z := AddCommGrpCat.of (ULift.{0} ℤ)
  let B := (constantSheaf S.smallEtaleTopology Ab).obj Z
  exact (adj.extEquiv (X := B) (Y := G) (n := n)).symm.trans (coverExtSourceIso (schemeCoverConstant V Z) G n)

end DimensionGrowth.EtaleCompactSections
