/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleAbsoluteFrobeniusSite
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleAutomorphismCohomology

/-! Comparison of the Stacks canonical restriction map in étale cohomology
with restriction of neighbourhoods by a scheme isomorphism. This applies
whenever the two base change functors on the small étale site are isomorphic,
in particular to the two descriptions of geometric Frobenius. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.EtaleCohomology
namespace DimensionGrowth.EtaleSiteComparison
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (g : X ⟶ Y) (a : X ≅ Y)
  (e : smallEtaleBaseChange g ≅ etaleBaseChange a.hom)
local notation "JX" => X.smallEtaleTopology
local notation "JY" => Y.smallEtaleTopology
local notation "B" => smallEtaleBaseChange g
local notation "D" => openSite a.hom
local notation "Ab" => AddCommGrpCat.{1}

/-- The counit at a neighbourhood V over Y gives a map from D(B(V))
to V. Restriction along this map is the unit of the sheaf adjunction. -/
def restrictionSiteAdjunction : (D) ⊣ (B) := by
  let chart : (D) ⊣ etaleBaseChange a.hom :=
    MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ a.hom (inferInstance : Etale a.hom) trivial
  exact chart.ofNatIsoRight e.symm

section Sheaves
variable (A : Type*) [Category* A] [HasWeakSheafify X.smallEtaleTopology A]
  [∀ P : Y.Etaleᵒᵖ ⥤ A, (smallEtaleBaseChange g).op.HasLeftKanExtension P]

/-- Inverse image formed by the Stacks left Kan extension, compared with
the project's explicit restriction of sheaves. -/
def stacksRestrictionIso :
    Functor.sheafPullbackConstruction.sheafPullback (B) A (JY) (JX) ≅ isoRestriction a A :=
  (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (B) A (JY) (JX)).leftAdjointUniq
    ((restrictionSiteAdjunction g a e).sheafPushforwardContinuous (E := A) (JX) (JY))

variable [HasLimitsOfSize.{0,0} A] [HasColimitsOfSize.{0,0} A]

/-- The same comparison for the project inverse image, which can also be
formed with small coefficients. -/
def restrictionInverseImageIso : arithmeticPullback g A ≅ isoRestriction a A :=
  ((etaleBaseChange g).sheafAdjunctionContinuous A (JY) (JX)).leftAdjointUniq
    ((restrictionSiteAdjunction g a e).sheafPushforwardContinuous (E := A) (JX) (JY))

/-- Both comparisons use the adjunction induced by the same site counit. -/
theorem restrictionInverseImageIso_eq :
    (restrictionInverseImageIso g a e A).hom = (arithmeticPullbackStacksIso g A).hom ≫
      (stacksRestrictionIso g a e A).hom :=
  (Adjunction.leftAdjointUniq_trans _ _ _).symm
end Sheaves

/-- Any inverse image left adjoint to the Stacks direct image sends the
constant-coefficient comparison to ordinary restriction of constant sections.
This applies to both abelian sheaves and module sheaves. -/
theorem restrictionLeftAdjoint_constant (A : Type*) [Category* A]
    [HasWeakSheafify X.smallEtaleTopology A] [HasWeakSheafify Y.smallEtaleTopology A]
    {L : Sheaf (JY) A ⥤ Sheaf (JX) A}
    (ad : L ⊣ (B).sheafPushforwardContinuous A (JY) (JX))
    {T : Y.Etale} (hT : IsTerminal T) (M : A) :
    ((((constantSheafAdj (JY) A hT).comp ad).leftAdjointUniq
      (constantSheafAdj (JX) A (hT.isTerminalObj (B)))).app M).inv ≫
      (ad.leftAdjointUniq ((restrictionSiteAdjunction g a e).sheafPushforwardContinuous
        (E := A) (JX) (JY))).hom.app ((constantSheaf (JY) A).obj M) =
      isoRestrictionConstant a A M := by
  let hBT := hT.isTerminalObj (B)
  let site := restrictionSiteAdjunction g a e
  let ad' := site.sheafPushforwardContinuous (E := A) (JX) (JY)
  let adT := (constantSheafAdj (JY) A hT).comp ad
  let adBT := constantSheafAdj (JX) A hBT
  let cY := (constantSheaf (JY) A).obj M
  let c := isoRestrictionConstant a A M
  rw [Iso.inv_comp_eq]
  change (ad.leftAdjointUniq ad').hom.app cY = (adT.leftAdjointUniq adBT).hom.app M ≫ c
  apply (adT.homEquiv M ((isoRestriction a A).obj cY)).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app,
    Adjunction.comp_homEquiv]
  change (constantSheafAdj (JY) A hT).homEquiv M _
      (ad.homEquiv cY _ ((ad.leftAdjointUniq ad').hom.app cY)) = _
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]
  let P := (Functor.const Y.Etaleᵒᵖ).obj M
  let Q := (Functor.const X.Etaleᵒᵖ).obj M
  simp only [adBT, constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj_unit_app,
    Category.id_comp]
  change (toSheafify (JY) P).app (op T) ≫ (ad'.unit.app cY).hom.app (op T) =
    (toSheafify (JX) Q).app (op ((B).obj T)) ≫ c.hom.app (op ((B).obj T))
  have hu : (ad'.unit.app cY).hom.app (op T) = cY.obj.map (site.counit.app T).op := by
    simp [ad', Adjunction.sheafPushforwardContinuous]
  rw [hu]
  have hc := NatTrans.congr_app (toSheafify_sheafifyLift (JX)
    (Functor.whiskerLeft (D).op (toSheafify (JY) P)) ((isoRestriction a A).obj cY).property)
    (op ((B).obj T))
  exact ((toSheafify (JY) P).naturality (site.counit.app T).op).symm.trans
    ((Category.id_comp _).trans hc.symm)

variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{1}] [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{1}]
local notation "InvImg" => etaleAbelianInverseImage.{0,0} g
local notation "β" => stacksRestrictionIso g a e Ab

/-- On every constant abelian sheaf the comparison identifies the
Stacks map with the map sending a constant to the same section on the
transformed neighbourhood. -/
theorem stacksRestrictionIso_constant (M : Ab) :
    ((etaleAbelianInverseImageConstantIso.{0,0} g).app M).inv ≫
      (β).hom.app ((constantSheaf (JY) Ab).obj M) = isoRestrictionConstant a Ab M := by
  let T : Y.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y) (by infer_instance)
  let hT : IsTerminal T := MorphismProperty.Over.mkIdTerminal _ _
  exact restrictionLeftAdjoint_constant g a e Ab
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (B) Ab (JY) (JX)) hT M

variable [HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1})]
  [HasExt.{1} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{1})]

/-- In all degrees the Stacks canonical restriction, followed by the
coefficient identification, is the project's geometric pullback. -/
theorem stacksRestrictionMap_eq_isoPullback (F : Sheaf (JY) Ab) (i : ℕ) (x : F.H.{1} i) :
    Sheaf.H.map ((β).hom.app F) i (etaleCohomologyRestrictionMap.{0,0,1} g F i x) =
      Sheaf.H.pullback (isoRestriction a Ab) (isoRestrictionConstant a Ab (AddCommGrpCat.of (ULift.{1} ℤ))) F i x := by
  let : (InvImg).Additive := etaleAbelianInverseImage_additive.{0,0} _
  let : PreservesFiniteLimits (InvImg) := etaleAbelianInverseImage_preservesFiniteLimits.{0,0} _
  let : (InvImg).IsLeftAdjoint := etaleAbelianInverseImage_isLeftAdjoint.{0,0} _
  rw [Sheaf.H.map_apply, etaleCohomologyRestrictionMap_apply.{0,0,1},
    Ext.comp_assoc_of_third_deg_zero, Ext.mapExactFunctor_comp_mk₀_natTransApp x (F := InvImg) (β).hom,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, stacksRestrictionIso_constant]
  rw [Sheaf.H.pullback_apply]

end DimensionGrowth.EtaleSiteComparison
