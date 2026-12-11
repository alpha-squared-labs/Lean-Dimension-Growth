/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleSliceCohomology
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Over
public import TauCeti.CategoryTheory.Sites.CoefficientEquivalence
public import TauCeti.CategoryTheory.Abelian.Exact

/-! Abelian étale cohomology at an arbitrary object of a slice. The exact
restriction adjunction follows from the corresponding result for integer
module sheaves. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleSlice
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] DimensionGrowth.ArtinSchreierTwist.sliceDense
  DimensionGrowth.ArtinSchreierTwist.sliceSheafify
variable {X : Scheme.{0}} (V : X.Etale)
local notation "J" => X.smallEtaleTopology
local notation "Ab" => AddCommGrpCat.{0}
local notation "Res" => (J).overPullback Ab V
local notation "Extn" => (Over.forget V).sheafPullback Ab ((J).over V) (J)

theorem abelianRestriction_preservesInjectives : (Res).PreservesInjectiveObjects where
  injective_obj {F} inj := by
    let E := (forget₂ (ModuleCat.{0} ℤ) Ab).asEquivalence
    let S := E.sheafCongrRight (J)
    let B := E.sheafCongrRight ((J).over V)
    let R := (J).overPullback (ModuleCat.{0} ℤ) V
    have : R.PreservesInjectiveObjects := restriction_preservesInjectives V ℤ (J)
    have h := B.functor.injective_obj_of_injective (R.injective_obj_of_injective
      (S.inverse.injective_obj_of_injective inj))
    apply Injective.of_iso ((Res).mapIso (S.counitIso.app F))
    simp only [B,S,Functor.comp_obj,Equivalence.sheafCongrRight_functor,Equivalence.sheafCongrRight_inverse] at h ⊢
    exact h

local instance (W : X.Etaleᵒᵖ) :
    HasColimitsOfShape (CostructuredArrow (Over.forget V).op W) Ab :=
  overForget_indexColimits V Ab W

/-- The slice has the same size of Ext groups as the small étale site of its source. -/
theorem abelianSliceGrothendieck : IsGrothendieckAbelian.{0} (Sheaf ((J).over V) Ab) :=
  IsGrothendieckAbelian.of_equivalence (DimensionGrowth.EtaleCompactSections.sliceSheafEquiv Ab V).symm
attribute [local instance] abelianSliceGrothendieck
local instance restrictionRightAdjoint : (Res).IsRightAdjoint :=
  (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Over.forget V) Ab _ _).isRightAdjoint
local instance extensionLeftAdjoint : (Extn).IsLeftAdjoint :=
  ((Over.forget V).sheafAdjunctionContinuous Ab _ _).isLeftAdjoint
local instance restrictionAdditive : (Res).Additive := ⟨rfl⟩
local instance abelianExtension_exact : PreservesFiniteLimits (Extn) := by
  have := abelianRestriction_preservesInjectives V
  have : (Extn).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_of_adjunction_of_preservesInjectiveObjects
      ((Over.forget V).sheafAdjunctionContinuous Ab _ _)
  exact Functor.preservesFiniteLimits_of_preservesMonomorphisms _

local instance restrictionColimits : PreservesColimitsOfSize.{0,0} (Res) :=
  (DimensionGrowth.EtaleCompactSections.coverRestrictionAdjunction Ab V).leftAdjoint_preservesColimits

/-- Restricting to the slice computes at each test object the same cohomology
as evaluation on its underlying object of the original étale site. -/
def abelianSliceObjectCohomology (F : Sheaf (J) Ab) (W : Over V) (n : ℕ) :
    F.H'.{0} n W.left ≃+ ((Res).obj F).H'.{0} n W := by
  let adj := (Over.forget V).sheafAdjunctionContinuous Ab ((J).over V) (J)
  let e := ((Abelian.extFunctor.{0} n).mapIso ((J).sheafPullbackFreeYonedaIso V W).op).app F
  exact e.addCommGroupIsoToAddEquiv.trans adj.extEquiv

end DimensionGrowth.EtaleSlice
