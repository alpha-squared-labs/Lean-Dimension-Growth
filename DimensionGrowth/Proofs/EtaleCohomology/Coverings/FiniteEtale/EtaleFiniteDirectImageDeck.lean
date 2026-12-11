/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFinitePushforwardExact
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleArithmeticCoverAction

/-! The finite direct-image comparison on ordinary étale cohomology
commutes with sheaf morphisms and with pullback by an automorphism over the base. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
variable {Y X : Scheme.{0}} (f : Y ⟶ X)
local notation "JX" => X.smallEtaleTopology
local notation "JY" => Y.smallEtaleTopology
local notation "bc" => etaleBaseChange f
local notation "pf" => (bc).sheafPushforwardContinuous Ab JX JY
local notation "adj" => (bc).sheafAdjunctionContinuous Ab JX JY
local notation "Z" => AddCommGrpCat.of (ULift.{0} ℤ)

/-- The adjoint of the inverse-image constant-sheaf comparison sends
a literal constant downstairs to the same constant upstairs. -/
def directImageConstant (M : Ab) :
    (constantSheaf JX Ab).obj M ⟶ (pf).obj ((constantSheaf JY Ab).obj M) :=
  (adj).unit.app _ ≫ (pf).map (arithmeticPullbackConstant Ab f M).hom

theorem directImageConstant_app (M : Ab) (U : X.Etaleᵒᵖ) :
    (toSheafify JX ((Functor.const _).obj M)).app U ≫ (directImageConstant f M).hom.app U =
      (toSheafify JY ((Functor.const _).obj M)).app ((bc).op.obj U) := by
  have : RepresentablyFlat (etaleBaseChange f) := flat_of_preservesFiniteLimits _
  have : (etaleBaseChange f).Final := final_of_representablyFlat _
  let e := arithmeticPullbackConstant Ab f M
  have h := NatTrans.congr_app
    ((bc).whiskerLeft_toSheafify_comp_sheafPullbackConstantSheafIso_inv Ab JX JY M) U
  change _ ≫ e.inv.hom.app _ = _ ≫ ((adj).unit.app _).hom.app _ at h
  change _ ≫ ((adj).unit.app _).hom.app _ ≫ e.hom.hom.app _ = _
  rw [← Category.assoc, ← h, Category.assoc]
  have cancel := NatTrans.congr_app (congrArg (·.hom) e.inv_hom_id) ((bc).op.obj U)
  change e.inv.hom.app _ ≫ e.hom.hom.app _ = 𝟙 _ at cancel
  rw [cancel, Category.comp_id]

local instance directImageAdditive : (pf).Additive := ⟨rfl⟩
local instance directImageFiniteLimits : PreservesFiniteLimits (pf) :=
  have : PreservesLimitsOfSize.{0,0} (pf) := (adj).rightAdjoint_preservesLimits
  inferInstance

/-- The inverse Shapiro comparison acts by the exact direct-image functor
on an extension, then pulls its source back along the constant-section map. -/
theorem finiteDirectImageCohomology_symm_apply [IsFinite f] (lift : HasEtaleCoverLiftNeighborhoods f)
    (G : Sheaf JY Ab) (n : ℕ) (x : Sheaf.H.{0} G n) :
    letI := finiteDirectImage_preservesFiniteColimits f lift
    (finiteDirectImageCohomology f lift G n).symm x =
      Sheaf.H.pullback (pf) (directImageConstant f Z) G n x := by
  have := finiteDirectImage_preservesFiniteColimits f lift
  let e := arithmeticPullbackConstant Ab f Z
  change (Abelian.Ext.mk₀ ((adj).unit.app _)).comp
      (((Abelian.Ext.mk₀ e.hom).comp x (zero_add n)).mapExactFunctor (pf)) (zero_add n) = _
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
    Abelian.Ext.mk₀_comp_mk₀_assoc, Sheaf.H.pullback_apply]
  rfl

/-- Naturality of finite direct-image Shapiro in the coefficient sheaf. -/
theorem finiteDirectImageCohomology_naturality [IsFinite f] (lift : HasEtaleCoverLiftNeighborhoods f)
    {G G' : Sheaf JY Ab} (v : G ⟶ G') (n : ℕ) (x : Sheaf.H.{0} ((pf).obj G) n) :
    finiteDirectImageCohomology f lift G' n (Sheaf.H.map ((pf).map v) n x) =
      Sheaf.H.map v n (finiteDirectImageCohomology f lift G n x) := by
  have := finiteDirectImage_preservesFiniteColimits f lift
  obtain ⟨y, rfl⟩ := (finiteDirectImageCohomology f lift G n).symm.surjective x
  rw [AddEquiv.apply_symm_apply, ← AddEquiv.eq_symm_apply,
    finiteDirectImageCohomology_symm_apply, finiteDirectImageCohomology_symm_apply,
    Sheaf.H.pullback_naturality]

variable (a : Y ≅ Y) (ha : a.hom ≫ f = f)
local notation "D" => isoRestriction a Ab

/-- On each base-changed étale neighbourhood, transport sections by
the geometric deck map that fixes the first projection. -/
def directImageDeckComparison (A : Type*) [Category* A] :
    (bc).sheafPushforwardContinuous A JX JY ≅
      isoRestriction a A ⋙ (bc).sheafPushforwardContinuous A JX JY :=
  (Functor.sheafPushforwardContinuousComp' (deckSiteIso f a ha) A JX JY JY).symm

theorem directImageDeckComparison_app (A : Type*) [Category* A] (G : Sheaf JY A)
    (U : X.Etaleᵒᵖ) :
    ((directImageDeckComparison f a ha A).hom.app G).hom.app U =
      G.obj.map (deckNeighbourhood f a ha U.unop).hom.op := by
  simp [directImageDeckComparison, deckSiteIso]

abbrev directImageDeckIso : (pf) ≅ D ⋙ (pf) := directImageDeckComparison f a ha Ab

/-- Deck transport and geometric pullback agree on the constant source of cohomology. -/
theorem directImageConstant_deck (M : Ab) :
    directImageConstant f M ≫ (directImageDeckIso f a ha).hom.app _ =
      directImageConstant f M ≫ (pf).map (isoRestrictionConstant a Ab M) := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext JX _ _ ((D ⋙ (pf)).obj ((constantSheaf JY Ab).obj M)).property
  ext U : 2
  change _ ≫ (directImageConstant f M).hom.app U ≫
      ((directImageDeckIso f a ha).hom.app _).hom.app U =
    _ ≫ (directImageConstant f M).hom.app U ≫ (isoRestrictionConstant a Ab M).hom.app _
  rw [← Category.assoc, ← Category.assoc, directImageConstant_app, directImageDeckComparison_app,
    toSheafify_app_const_comp_map]
  exact (NatTrans.congr_app (toSheafify_sheafifyLift JY
    (Functor.whiskerLeft (openSite a.hom).op (toSheafify JY ((Functor.const _).obj M))) _) ((bc).op.obj U)).symm

/-- In every degree, the deck action on the finite direct image induces
the geometric pullback upstairs, followed by the given coefficient map. -/
theorem finiteDirectImageCohomology_deck [IsFinite f] (lift : HasEtaleCoverLiftNeighborhoods f)
    {G G' : Sheaf JY Ab} (v : (D).obj G ⟶ G') (n : ℕ) (x : Sheaf.H.{0} ((pf).obj G) n) :
    finiteDirectImageCohomology f lift G' n
      (Sheaf.H.map ((directImageDeckIso f a ha).hom.app G ≫ (pf).map v) n x) =
    Sheaf.H.map v n (Sheaf.H.pullback D (isoRestrictionConstant a Ab Z) G n
      (finiteDirectImageCohomology f lift G n x)) := by
  have := finiteDirectImage_preservesFiniteColimits f lift
  obtain ⟨y, rfl⟩ := (finiteDirectImageCohomology f lift G n).symm.surjective x
  rw [AddEquiv.apply_symm_apply, ← AddEquiv.eq_symm_apply,
    finiteDirectImageCohomology_symm_apply, finiteDirectImageCohomology_symm_apply,
    Sheaf.H.map_comp_apply, Sheaf.H.map_app_pullback, directImageConstant_deck,
    Sheaf.H.pullback_comp_apply, Sheaf.H.pullback_naturality]
  rfl

end DimensionGrowth.EtaleCompactSections
