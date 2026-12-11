/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientPullback
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleArithmeticCoverAction

/-! The comparison of coefficient universes commutes with the adjunction
unit for inverse image. This identifies the map on sections coming from
the arithmetic scheme for both models of étale inverse image. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleSiteComparison
public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
local notation "H" => AffineEtale.Spec Y
local notation "G" => etaleBaseChange f
local notation "HG" => AffineEtale.Spec Y ⋙ etaleBaseChange f
local notation "J" => AffineEtale.topology Y
local notation "K" => Y.smallEtaleTopology
local notation "V" => X.smallEtaleTopology
local instance : (HG).IsContinuous (J) (V) := Functor.isContinuous_comp (H) (G) (J) (K) (V)

variable (A : Type*) [Category* A] [HasLimitsOfSize.{0,0} A] [HasColimitsOfSize.{0,0} A]
  [HasWeakSheafify X.smallEtaleTopology A]
local instance : ((H).sheafPushforwardContinuous A (J) (K)).IsEquivalence :=
  Functor.isEquivalence_of_isOneHypercoverDense.{0} _ _ _ _
local instance : ((HG).sheafPushforwardContinuous A (J) (V)).IsRightAdjoint :=
  Functor.isRightAdjoint_sheafPushforwardContinuous_of_essentiallySmall.{0} _ _ _ _

local notation "U" => (H).sheafPushforwardContinuous A (J) (K)
local notation "Q" => (G).sheafPushforwardContinuous A (K) (V)
local notation "B" => (HG).sheafPushforwardContinuous A (J) (V)
local notation "adH" => (H).sheafAdjunctionContinuous A (J) (K)
local notation "adG" => (G).sheafAdjunctionContinuous A (K) (V)
local notation "adHG" => (HG).sheafAdjunctionContinuous A (J) (V)

/-- Computing the pullback on the affine basis preserves the sections supplied
by the unit of the small étale pullback adjunction. -/
theorem affineSourcePullback_unit (F : Sheaf (K) A) :
    (adHG).unit.app ((U).obj F) ≫ (B).map ((affineSourcePullbackIso f A).hom.app F) =
      (U).map ((adG).unit.app F) := by
  let e := Functor.sheafPullbackComp (H) (G) A (J) (K) (V)
  let c := (adH).counit.app F
  have u := Functor.sheafAdjunctionContinuous_comp_unit_app (H) (G) A (J) (K) (V) ((U).obj F)
  have v : (affineSourcePullbackIso f A).hom.app F = e.inv.app _ ≫ (arithmeticPullback f A).map c := by
    simp [affineSourcePullbackIso,e,c]
  rw [v]
  change (adHG).unit.app ((U).obj F) ≫ (U).map ((Q).map (e.inv.app _ ≫ (arithmeticPullback f A).map c)) = _
  rw [u]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [show (Functor.sheafPullbackComp (H) (G) A (J) (K) (V)).hom.app ((U).obj F) ≫
    e.inv.app _ ≫ (arithmeticPullback f A).map c = (arithmeticPullback f A).map c from
    e.hom_inv_id_app_assoc _ _]
  have h := (adG).unit.naturality c
  change c ≫ (adG).unit.app F = (adG).unit.app _ ≫ (Q).map ((arithmeticPullback f A).map c) at h
  refine (congrArg (fun w ↦ (adH).unit.app ((U).obj F) ≫ (U).map w) h.symm).trans ?_
  rw [Functor.map_comp, ← Category.assoc]
  rw [show (adH).unit.app ((U).obj F) ≫ (U).map c = 𝟙 _ from (adH).right_triangle_components F,
    Category.id_comp]

local instance (P : Y.AffineEtaleᵒᵖ ⥤ A) : (HG).op.HasPointwiseLeftKanExtension P := fun W ↦ by
  have := hasColimitsOfShape_of_essentiallySmall.{0} (CostructuredArrow (HG).op W) A
  infer_instance

local notation "adK" => Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (HG) A (J) (V)

/-- The same unit identity for the explicit sheafified Kan extension. -/
theorem affineSourceKanPullback_unit (F : Sheaf (K) A) :
    (adK).unit.app ((U).obj F) ≫ (B).map ((affineSourceKanPullbackIso f A).hom.app F) =
      (U).map ((adG).unit.app F) := by
  change (adK).unit.app ((U).obj F) ≫ (B).map (((adK).leftAdjointUniq (adHG)).hom.app _ ≫
    (affineSourcePullbackIso f A).hom.app F) = _
  rw [Functor.map_comp, ← Category.assoc, Adjunction.unit_leftAdjointUniq_hom_app]
  exact affineSourcePullback_unit f A F

section Lift
local notation "A₀" => AddCommGrpCat.{0}
local notation "A₁" => AddCommGrpCat.{1}
local notation "Λ" => AddCommGrpCat.uliftFunctor.{1,0}
local notation "LX" => sheafCompose (V) (Λ)
local notation "LY" => sheafCompose (K) (Λ)
local notation "LB" => sheafCompose (J) (Λ)
local notation "P₁" => (G).sheafPushforwardContinuous (A₁) (K) (V)
local notation "B₁" => (HG).sheafPushforwardContinuous (A₁) (J) (V)
local notation "B₀" => (HG).sheafPushforwardContinuous (A₀) (J) (V)
local notation "H₁" => (H).sheafPushforwardContinuous (A₁) (J) (K)
local notation "H₀" => (H).sheafPushforwardContinuous (A₀) (J) (K)
local notation "k₁" => Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (HG) (A₁) (J) (V)
local notation "k₀" => Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (HG) (A₀) (J) (V)
local instance (S : Scheme.{0}) : HasSheafify S.smallEtaleTopology (A₁) :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance (S : Scheme.{0}) :
    S.smallEtaleTopology.PreservesSheafification (Λ) := (smallEtaleCoefficientLiftProperties S).1

/-- A section pulled back from the arithmetic site gives the same section
after lifting coefficients in either order. -/
theorem coefficientLiftArithmeticPullback_unit (F : Sheaf (K) (A₀)) :
    ((G).sheafAdjunctionContinuous (A₁) (K) (V)).unit.app ((LY).obj F) ≫
      (P₁).map ((coefficientLiftArithmeticPullback f).hom.app F) =
    (LY).map (((G).sheafAdjunctionContinuous (A₀) (K) (V)).unit.app F) := by
  let e₀ := (affineSourceKanPullbackIso f (A₀)).app F
  let e₁ := (affineSourceKanPullbackIso f (A₁)).app ((LY).obj F)
  let m := (HG).sheafPullbackConstructionSheafComposeMate (A₀) (J) (V) (Λ)
  let F' := (H₀).obj F
  have factor : (coefficientLiftArithmeticPullback f).hom.app F =
      e₁.inv ≫ m.app F' ≫ (LX).map e₀.hom := by
    simp [coefficientLiftArithmeticPullback,e₀,e₁,F',m]
  have mate : (k₁).unit.app ((LB).obj F') ≫ (B₁).map (m.app F') =
      (LB).map ((k₀).unit.app F') := by
    let q := TwoSquare.mk _ _ _ _ ((HG).sheafComposeSheafPushforwardIso (A₀) (J) (V) (Λ)).inv
    have hm := unit_mateEquiv_symm (k₀) (k₁) q F'
    exact hm.symm.trans (Category.comp_id _)
  apply (H₁).map_injective
  rw [Functor.map_comp, ← affineSourceKanPullback_unit f (A₁) ((LY).obj F), factor]
  change ((_ ≫ (B₁).map e₁.hom) ≫ (B₁).map (e₁.inv ≫ m.app F' ≫ (LX).map e₀.hom)) =
    (LB).map ((H₀).map (((G).sheafAdjunctionContinuous (A₀) (K) (V)).unit.app F))
  rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc, Functor.map_comp, ← Category.assoc]
  refine (congrArg (· ≫ (B₁).map ((LX).map e₀.hom)) mate).trans ?_
  change (LB).map ((k₀).unit.app F') ≫ (LB).map ((B₀).map e₀.hom) = _
  exact ((LB).map_comp _ _).symm.trans (congrArg (LB).map (affineSourceKanPullback_unit f (A₀) F))

local notation "ks" => Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (G) (A₁) (K) (V)

/-- The Stacks inverse-image comparison sends the adjunction unit in the
larger coefficient universe to the lift of the original unit. -/
theorem coefficientLiftStacksInverseImage_unit (F : Sheaf (K) (A₀)) :
    (ks).unit.app ((LY).obj F) ≫ (P₁).map ((coefficientLiftStacksInverseImage f).hom.app F) =
      (LY).map (((G).sheafAdjunctionContinuous (A₀) (K) (V)).unit.app F) := by
  let ar := (G).sheafAdjunctionContinuous (A₁) (K) (V)
  change (ks).unit.app ((LY).obj F) ≫ (P₁).map (((ks).leftAdjointUniq ar).hom.app _ ≫
    (coefficientLiftArithmeticPullback f).hom.app F) = _
  rw [Functor.map_comp, ← Category.assoc, Adjunction.unit_leftAdjointUniq_hom_app]
  exact coefficientLiftArithmeticPullback_unit f F

end Lift
end
end DimensionGrowth.EtaleSiteComparison

namespace DimensionGrowth.EtaleSiteComparison
public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (f : X ⟶ Y) (a : X ≅ X) (ha : a.hom ≫ f = f)
local notation "J" => X.smallEtaleTopology
local notation "K" => Y.smallEtaleTopology
local notation "A₀" => AddCommGrpCat.{0}
local notation "A₁" => AddCommGrpCat.{1}
local notation "Λ" => AddCommGrpCat.uliftFunctor.{1,0}
local notation "LX" => sheafCompose (J) (Λ)
local notation "LY" => sheafCompose (K) (Λ)
local notation "P" A:arg => isoRestriction a A
local notation "G" A:arg => (etaleBaseChange f).sheafAdjunctionContinuous A (K) (J)
local notation "Q" A:arg => (isoRestrictionEquiv a A).toAdjunction
local notation "R" A:arg => (etaleBaseChange f).sheafPushforwardContinuous A (K) (J)
local notation "s" A:arg => Functor.sheafPushforwardContinuousComp'
  (deckSiteIso f a.symm (inv_over f a ha)) A (K) (J) (J)
section
variable (A : Type*) [Category* A] [HasLimitsOfSize.{0,0} A] [HasColimitsOfSize.{0,0} A]
  [HasWeakSheafify X.smallEtaleTopology A]
/-- Under the composite adjunction the deck descent has transpose given
by the pullback unit followed by the deck comparison of direct images. -/
theorem deckArithmeticIso_transpose (F : Sheaf (K) A) :
    (((G A).comp (Q A)).homEquiv F _) ((deckArithmeticIso f a ha A).hom.app F) =
      (G A).unit.app F ≫ (s A).inv.app ((arithmeticPullback f A).obj F) := by
  let ad := (G A).comp (Q A)
  let ad' := ad.ofNatIsoRight (s A)
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app ad' (G A) F
  change (ad.ofNatIsoRight (s A)).homEquiv F _ _ = _ at h
  rw [Adjunction.homEquiv_ofNatIsoRight_apply] at h
  exact (Iso.eq_comp_inv ((s A).app _)).mpr h
end
local instance : HasSheafify (J) (A₁) :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
set_option maxRecDepth 4096 in
/-- Lifting arithmetic coefficients carries the original deck descent
to the independently constructed large-universe descent. -/
theorem coefficientLiftArithmeticPullback_deck (F : Sheaf (K) (A₀)) :
    (P A₁).map ((coefficientLiftArithmeticPullback f).hom.app F) ≫
      (LX).map ((deckArithmeticIso f a ha (A₀)).hom.app F) =
    (deckArithmeticIso f a ha (A₁)).hom.app ((LY).obj F) ≫
      (coefficientLiftArithmeticPullback f).hom.app F := by
  let e := (coefficientLiftArithmeticPullback f).hom.app F
  let d := (deckArithmeticIso f a ha (A₀)).hom.app F
  apply (((G A₁).comp (Q A₁)).homEquiv _ _).injective
  have rhs := Adjunction.homEquiv_naturality_right ((G A₁).comp (Q A₁))
    ((deckArithmeticIso f a ha (A₁)).hom.app ((LY).obj F)) e
  rw [deckArithmeticIso_transpose] at rhs
  refine Eq.trans ?_ rhs.symm
  let W := (arithmeticPullback f (A₀)).obj F
  let v := (Q A₀).homEquiv W W d
  have hres : (Q A₁).homEquiv ((LX).obj W) ((LX).obj W) ((LX).map d) = (LX).map v := by rfl
  change (G A₁).homEquiv _ _ ((Q A₁).homEquiv ((arithmeticPullback f (A₁)).obj ((LY).obj F)) ((LX).obj W) ((P A₁).map e ≫ (LX).map d)) = _
  have hd := (Q A₁).homEquiv_naturality_left e
    (show (P A₁).obj ((LX).obj W) ⟶ (LX).obj W from (LX).map d)
  refine (congrArg ((G A₁).homEquiv _ _) (hd.trans (congrArg (e ≫ ·) hres))).trans ?_
  rw [Adjunction.homEquiv_unit]
  have hu := coefficientLiftArithmeticPullback_unit f F
  change (G A₁).unit.app ((LY).obj F) ≫ (R A₁).map e = _ at hu
  rw [Functor.map_comp, ← Category.assoc, hu]
  have lower := deckArithmeticIso_transpose f a ha (A₀) F
  change (G A₀).unit.app F ≫ (R A₀).map v = _ at lower
  change (LY).map ((G A₀).unit.app F) ≫ (LY).map ((R A₀).map v) = _
  rw [← Functor.map_comp, lower, Functor.map_comp, ← hu, Category.assoc, Category.assoc]
  exact congrArg ((G A₁).unit.app ((LY).obj F) ≫ ·) ((s A₁).inv.naturality e)
end
end DimensionGrowth.EtaleSiteComparison
