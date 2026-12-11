/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleStacksSiteCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleAbsoluteFrobeniusSite
public import StacksFrontier.CategoryTheory.Sites.PullbackSheafComposeMate

/-! The inverse image of a small abelian sheaf commutes with raising its
coefficient universe. We compute it on the affine étale basis of the source
site of the base-change functor. Its comma categories are essentially small
even for a scheme morphism that does not preserve affine charts. -/

@[expose] public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EtaleSiteComparison
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "Ab₀" => AddCommGrpCat.{0}
local notation "Ab₁" => AddCommGrpCat.{1}
local notation "U" => AddCommGrpCat.uliftFunctor.{1,0}

variable {X Y : Scheme.{0}} (f : X ⟶ Y)
local notation "JX" => X.smallEtaleTopology
local notation "JY" => Y.smallEtaleTopology
local notation "Jaff" => AffineEtale.topology Y
local notation "H" => AffineEtale.Spec Y
local notation "G" => etaleBaseChange f
local notation "HG" => AffineEtale.Spec Y ⋙ etaleBaseChange f

local instance : (HG).IsContinuous (Jaff) (JX) :=
  Functor.isContinuous_comp (H) (G) (Jaff) (JY) (JX)

local instance affinePointwiseKan (A : Type*) [Category* A] [HasColimitsOfSize.{0,0} A]
    (P : Y.AffineEtaleᵒᵖ ⥤ A) : (HG).op.HasPointwiseLeftKanExtension P := fun V ↦ by
  have := hasColimitsOfShape_of_essentiallySmall.{0} (CostructuredArrow (HG).op V) A
  infer_instance

section Basis
variable (A : Type*) [Category* A] [HasLimitsOfSize.{0,0} A] [HasColimitsOfSize.{0,0} A]
  [HasWeakSheafify X.smallEtaleTopology A]

local instance : ((H).sheafPushforwardContinuous A (Jaff) (JY)).IsEquivalence :=
  Functor.isEquivalence_of_isOneHypercoverDense.{0} _ _ _ _
local instance : ((HG).sheafPushforwardContinuous A (Jaff) (JX)).IsRightAdjoint :=
  Functor.isRightAdjoint_sheafPushforwardContinuous_of_essentiallySmall.{0} _ _ _ _

/-- Restricting an arithmetic sheaf to the affine basis before computing
its inverse image yields the original inverse image. -/
def affineSourcePullbackIso :
    (H).sheafPushforwardContinuous A (Jaff) (JY) ⋙ (HG).sheafPullback A (Jaff) (JX) ≅
      arithmeticPullback f A := by
  let adj := (H).sheafAdjunctionContinuous A (Jaff) (JY)
  exact Functor.isoWhiskerLeft _ (Functor.sheafPullbackComp (H) (G) A (Jaff) (JY) (JX)).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (asIso adj.counit) _ ≪≫ Functor.leftUnitor _

/-- The same calculation with the explicit Kan-extension model over the
essentially small basis. -/
def affineSourceKanPullbackIso :
    (H).sheafPushforwardContinuous A (Jaff) (JY) ⋙
      Functor.sheafPullbackConstruction.sheafPullback (HG) A (Jaff) (JX) ≅ arithmeticPullback f A :=
  Functor.isoWhiskerLeft _ ((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (HG) A (Jaff) (JX)).leftAdjointUniq
    ((HG).sheafAdjunctionContinuous A (Jaff) (JX))) ≪≫ affineSourcePullbackIso f A
end Basis

local instance (S : Scheme.{0}) : HasSheafify S.smallEtaleTopology Ab₁ :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance (S : Scheme.{0}) : S.smallEtaleTopology.PreservesSheafification U :=
  (smallEtaleCoefficientLiftProperties S).1

local notation "LY" => sheafCompose (JY) (U)
local notation "LX" => sheafCompose (JX) (U)

/-- Inverse image commutes with the coefficient lift, naturally in the
arithmetic sheaf, including all transition maps of a torsion tower. -/
def coefficientLiftArithmeticPullback :
    (LY) ⋙ arithmeticPullback f Ab₁ ≅ arithmeticPullback f Ab₀ ⋙ (LX) := by
  let R₀ := (H).sheafPushforwardContinuous Ab₀ (Jaff) (JY)
  let R₁ := (H).sheafPushforwardContinuous Ab₁ (Jaff) (JY)
  let K₀ := Functor.sheafPullbackConstruction.sheafPullback (HG) Ab₀ (Jaff) (JX)
  let K₁ := Functor.sheafPullbackConstruction.sheafPullback (HG) Ab₁ (Jaff) (JX)
  let Laff := sheafCompose (Jaff) (U)
  let m := (HG).sheafPullbackConstructionSheafComposeMate Ab₀ (Jaff) (JX) (U)
  calc
    _ ≅ (LY) ⋙ R₁ ⋙ K₁ := Functor.isoWhiskerLeft _ (affineSourceKanPullbackIso f Ab₁).symm
    _ ≅ ((LY) ⋙ R₁) ⋙ K₁ := (Functor.associator _ _ _).symm
    _ ≅ (R₀ ⋙ Laff) ⋙ K₁ := Iso.refl _
    _ ≅ R₀ ⋙ Laff ⋙ K₁ := Functor.associator _ _ _
    _ ≅ R₀ ⋙ K₀ ⋙ (LX) := Functor.isoWhiskerLeft R₀ (asIso m)
    _ ≅ (R₀ ⋙ K₀) ⋙ (LX) := (Functor.associator _ _ _).symm
    _ ≅ _ := Functor.isoWhiskerRight (affineSourceKanPullbackIso f Ab₀) _

/-- The canonical Stacks inverse image of the lifted arithmetic sheaf
is naturally isomorphic to the lift of the original small inverse image. -/
def coefficientLiftStacksInverseImage :
    (LY) ⋙ Stacks.EtaleCohomology.etaleAbelianInverseImage.{0,0} f ≅
      arithmeticPullback f Ab₀ ⋙ (LX) :=
  Functor.isoWhiskerLeft _ (arithmeticPullbackStacksIso f Ab₁).symm ≪≫ coefficientLiftArithmeticPullback f

end DimensionGrowth.EtaleSiteComparison
