/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineHigherUniverse
public import TauCeti.CategoryTheory.Sites.ComposeAndSheafify
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small

/-! Raising the coefficient universe from the project's original abelian
sheaves to the Stacks universe commutes with inverse image on the small étale
site. The affine étale subsite keeps the pointwise left Kan extensions small. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleSiteComparison
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "A" => AddCommGrpCat.{0}
local notation "B" => AddCommGrpCat.{1}
local notation "U" => AddCommGrpCat.uliftFunctor.{1,0}
local notation "lift" J:arg => sheafCompose J (U)
section SmallSource
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [EssentiallySmall.{0} C]
  (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D) [G.IsContinuous J K]
  [HasSheafify K A] [HasSheafify K B] [K.PreservesSheafification (U)]
local instance smallComma (z : Dᵒᵖ) : HasColimitsOfShape (CostructuredArrow G.op z) A :=
  hasColimitsOfShape_of_essentiallySmall.{0} _ _
local instance liftComma (z : Dᵒᵖ) : PreservesColimitsOfShape (CostructuredArrow G.op z) (U) :=
  preservesColimitsOfShape_of_equiv (equivSmallModel.{0} (CostructuredArrow G.op z)).symm _
local instance pointwiseSmall (P : Cᵒᵖ ⥤ A) : G.op.HasPointwiseLeftKanExtension P :=
  fun z ↦ inferInstanceAs (HasColimit (CostructuredArrow.proj G.op z ⋙ P))
local instance preserveExtensions : (U).PreservesLeftKanExtensions G.op := fun _ ↦ inferInstance

/-- Inverse image commutes with the abelian coefficient lift for a continuous
site functor with essentially small source and small morphism sets. -/
def smallSourceInverseCoefficientLift :
    G.sheafPullback A J K ⋙ (lift K) ≅ (lift J) ⋙ G.sheafPullback B J K := by
  let e := Functor.isoWhiskerLeft (presheafToSheaf K A)
    (Sheaf.composeAndSheafifyIsoSheafCompose K (U)).symm ≪≫
      presheafToSheafCompComposeAndSheafifyIso K (U)
  exact Functor.isoWhiskerRight (Functor.sheafPullbackConstruction.sheafPullbackIso G A J K) _ ≪≫
    Functor.isoWhiskerLeft (sheafToPresheaf J A ⋙ G.op.lan) e ≪≫
    Functor.isoWhiskerLeft (sheafToPresheaf J A)
      (Functor.isoWhiskerRight ((U).lanCompIsoOfPreserves G.op) (presheafToSheaf K B)) ≪≫
    Functor.isoWhiskerLeft (lift J) (Functor.sheafPullbackConstruction.sheafPullbackIso G B J K).symm

end SmallSource

variable {X Y : Scheme.{0}} (p : X ⟶ Y)
local instance inverseLargeSheafify (Z : Scheme.{0}) : HasSheafify Z.smallEtaleTopology B :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance inverseLiftSheafification (Z : Scheme.{0}) :
    Z.smallEtaleTopology.PreservesSheafification (U) := (smallEtaleCoefficientLiftProperties Z).1
local instance : HasLimitsOfSize.{0,0} B := hasLimitsOfSizeOfUnivLE _
local instance : HasColimitsOfSize.{0,0} B := hasColimitsOfSizeOfUnivLE _
local notation "J" => Y.smallEtaleTopology
local notation "K" => X.smallEtaleTopology
local notation "J₀" => Scheme.AffineEtale.topology Y
local notation "a" => Scheme.AffineEtale.Spec Y
local notation "G" => etaleBaseChange p
local notation "r" M:arg => (a).sheafPushforwardContinuous M (J₀) (J)
local instance restricted (M : Type*) [Category* M] [HasLimitsOfSize.{0,0} M] :
    (r M).IsEquivalence := Functor.isEquivalence_of_isOneHypercoverDense _ _ _ _
local instance composed : ((a) ⋙ G).IsContinuous (J₀) (K) :=
  Functor.isContinuous_comp (a) (G) (J₀) (J) (K)

local instance inverseCompositeRight (M : Type*) [Category* M] [HasLimitsOfSize.{0,0} M]
    [HasColimitsOfSize.{0,0} M] [HasWeakSheafify (K) M] :
    (((a) ⋙ G).sheafPushforwardContinuous M (J₀) (K)).IsRightAdjoint :=
  Functor.isRightAdjoint_sheafPushforwardContinuous_comp (a) (G) M (J₀) (J) (K)

private def inverseViaAffine (M : Type*) [Category* M] [HasLimitsOfSize.{0,0} M]
    [HasColimitsOfSize.{0,0} M] [HasWeakSheafify (K) M]
    (F : Sheaf (J) M) :
    (arithmeticPullback p M).obj F ≅ (((a) ⋙ G).sheafPullback M (J₀) (K)).obj ((r M).obj F) :=
  (arithmeticPullback p M).mapIso (asIso (((a).sheafAdjunctionContinuous M (J₀) (J)).counit.app F)).symm ≪≫
    (Functor.sheafPullbackComp (a) G M (J₀) (J) (K)).app _

/-- On the full small étale site over an arbitrary scheme map, inverse image
commutes with lifting the original abelian sheaf to universe one. -/
@[no_expose] def smallEtaleInverseCoefficientLift (F : Sheaf (J) A) :
    (lift (K)).obj ((arithmeticPullback p A).obj F) ≅
      (arithmeticPullback p B).obj ((lift (J)).obj F) := by
  let e := smallSourceInverseCoefficientLift ((a) ⋙ G) (J₀) (K)
  exact (lift (K)).mapIso (inverseViaAffine p A F) ≪≫ e.app ((r A).obj F) ≪≫
    (inverseViaAffine p B ((lift (J)).obj F)).symm

end DimensionGrowth.EndpointOrthogonality
