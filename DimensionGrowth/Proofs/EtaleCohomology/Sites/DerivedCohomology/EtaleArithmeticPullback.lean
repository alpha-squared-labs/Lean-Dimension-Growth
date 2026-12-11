/-
Parts adapted from TauCeti, AlgebraicGeometry/Sites/Etale/Pullback.lean.
Copyright (c) 2026 The Tau Ceti contributors. Apache 2.0.
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleAutomorphismCohomology
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import TauCeti.CategoryTheory.Sites.Pullback
public import TauCeti.CategoryTheory.Sites.Point.Comap

/-! Étale inverse image from the arithmetic model in the coefficient
universe used for the pencil. A deck isomorphism of the geometric
scheme has a canonical coefficient identification on this inverse
image, functorial in the entire arithmetic sheaf. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
namespace DimensionGrowth.EtaleCompactSections

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y)
local notation "JX" => X.smallEtaleTopology
local notation "JY" => Y.smallEtaleTopology

local instance (g : X ⟶ Y) : MorphismProperty.HasPullbacksAlong (@Etale) g where
  hasPullback _ _ := inferInstance

local instance (g : X ⟶ Y) : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale) g where
  of_isPullback := MorphismProperty.IsStableUnderBaseChange.of_isPullback

abbrev etaleBaseChange : Y.Etale ⥤ X.Etale := MorphismProperty.Over.pullback (@Etale) ⊤ f

instance : PreservesFiniteLimits (etaleBaseChange f) :=
  have : MorphismProperty.IsStableUnderBaseChange @Etale := inferInstance
  have : MorphismProperty.HasOfPostcompProperty (@Etale) (@Etale) := inferInstance
  inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback (@Etale) ⊤ f))

theorem etaleBaseChange_cover : CoverPreserving JY JX (etaleBaseChange f) where
  cover_preserve {W D} hD := by
    apply (covering_iff _).mpr
    intro z
    obtain ⟨V,g,v,hg,hv⟩ := (covering_iff D).mp hD (pullback.fst W.hom f z)
    let h := pullback.map V.hom f W.hom f g.left (𝟙 X) (𝟙 Y)
      (by simp) (by simp)
    have eq : ((etaleBaseChange f).map g).left = h := by
      change pullback.lift _ _ _ = _
      apply pullback.hom_ext <;> simp [h]
    have : Mono (𝟙 Y) := ⟨fun _ _ ht ↦ by simpa only [Category.comp_id] using ht⟩
    obtain ⟨u,hu⟩ : z ∈ Set.range h := (Scheme.Pullback.range_map V.hom f W.hom f
      g.left (𝟙 X) (𝟙 Y) (by simp) (by simp)).symm.subset
      ⟨⟨v,hv⟩,⟨pullback.snd W.hom f z,rfl⟩⟩
    exact ⟨_,(etaleBaseChange f).map g,u,Sieve.image_mem_functorPushforward _ _ hg,eq ▸ hu⟩

instance : (etaleBaseChange f).IsContinuous JY JX := by
  let F := etaleBaseChange f
  have : RepresentablyFlat F := flat_of_preservesFiniteLimits _
  exact Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ F)
    (etaleBaseChange_cover f)

variable (A : Type*) [Category* A]

include f in
instance etaleDirectImage_rightAdjoint [HasLimitsOfSize.{0,0} A] [HasColimitsOfSize.{0,0} A]
    [HasWeakSheafify X.smallEtaleTopology A] :
    ((etaleBaseChange f).sheafPushforwardContinuous A JY JX).IsRightAdjoint :=
  let F := etaleBaseChange f
  have := Functor.isEquivalence_of_isOneHypercoverDense.{0}
    (AffineEtale.Spec Y) (AffineEtale.topology Y) JY A
  have := Functor.isContinuous_comp (AffineEtale.Spec Y) F (AffineEtale.topology Y) JY JX
  have := Functor.isRightAdjoint_sheafPushforwardContinuous_of_essentiallySmall.{0}
    (AffineEtale.Spec Y ⋙ F) A (AffineEtale.topology Y) JX
  Functor.isRightAdjoint_sheafPushforwardContinuous_of_isEquivalence F A JY JX
    (AffineEtale.topology Y) (AffineEtale.Spec Y)

abbrev arithmeticPullback [((etaleBaseChange f).sheafPushforwardContinuous A JY JX).IsRightAdjoint] :=
  (etaleBaseChange f).sheafPullback A JY JX

/-- Pullback on sheaves evaluated at the actual geometric point. -/
def arithmeticPullbackStalk [HasProducts.{0} A] [HasColimitsOfSize.{0,0} A]
    [((etaleBaseChange f).sheafPushforwardContinuous A JY JX).IsRightAdjoint]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    arithmeticPullback f A ⋙ (Scheme.pointSmallEtale s).sheafFiber ≅
      (Scheme.pointSmallEtale (s ≫ f)).sheafFiber :=
  (Scheme.pointSmallEtale s).sheafPullbackCompSheafFiberIso (Ψ := Scheme.pointSmallEtale (s ≫ f)) (etaleBaseChange f)
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (MorphismProperty.Over.pullbackCompForgetIso (P := @Etale) (Q := ⊤) f) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (Scheme.Etale.forget Y)
        ((CategoryTheory.Over.mapPullbackAdj f).compCoyonedaIso.app (op (CategoryTheory.Over.mk s))).symm) A

end DimensionGrowth.EtaleCompactSections
