/-
The étale site argument is adapted from TauCeti's
AlgebraicGeometry/Sites/Etale/{Pullback,LocallyConstant}.lean.
Copyright (c) 2026 The Tau Ceti contributors. Apache 2.0.
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleArithmeticPullback
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierLocalTrivialization
public import TauCeti.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.ComposeAndSheafify
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence

/-! A locally constant coefficient sheaf stays locally constant under
arithmetic inverse image. The trivializations are pulled back along the
same étale covers. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EtaleCompactSections
open ArtinSchreierTwist

attribute [local instance] ArtinSchreierTwist.sliceDense
local instance : MorphismProperty.IsStableUnderComposition (@Etale.{0}) :=
  MorphismProperty.IsMultiplicative.toIsStableUnderComposition

local instance {S T : Scheme.{0}} (g : S ⟶ T) : MorphismProperty.HasPullbacksAlong (@Etale) g where
  hasPullback _ _ := inferInstance
local instance {S T : Scheme.{0}} (g : S ⟶ T) : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale) g where
  of_isPullback := MorphismProperty.IsStableUnderBaseChange.of_isPullback

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y Z : Scheme.{0}} (A : Type*) [Category.{0} A]
  [HasLimitsOfSize.{0,0} A] [HasColimitsOfSize.{0,0} A] [∀ S : Scheme.{0}, HasWeakSheafify S.smallEtaleTopology A]

def arithmeticPullbackComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    arithmeticPullback (f ≫ g) A ≅ arithmeticPullback g A ⋙ arithmeticPullback f A :=
  let e : etaleBaseChange g ⋙ etaleBaseChange f ≅ etaleBaseChange (f ≫ g) :=
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f g).symm
  (Functor.sheafPullbackComp' e A Z.smallEtaleTopology Y.smallEtaleTopology X.smallEtaleTopology).symm

def arithmeticPullbackSquare {X' Y' : Scheme.{0}} (f : X ⟶ Y) (g : Y' ⟶ Y) (a : X' ⟶ X) (b : X' ⟶ Y')
    (w : a ≫ f = b ≫ g) :
    arithmeticPullback f A ⋙ arithmeticPullback a A ≅ arithmeticPullback g A ⋙ arithmeticPullback b A :=
  (arithmeticPullbackComp A a f).symm ≪≫
    eqToIso (congrArg (fun v : X' ⟶ Y ↦ arithmeticPullback v A) w) ≪≫ arithmeticPullbackComp A b g

/-- Along an open immersion the inverse image restricts an étale
neighbourhood by postcomposing its structure map with the immersion. -/
def arithmeticPullbackOpenRestriction (j : X ⟶ Y) [IsOpenImmersion j] :
    arithmeticPullback j A ≅ (openSite j).sheafPushforwardContinuous A X.smallEtaleTopology Y.smallEtaleTopology :=
  let adj : openSite j ⊣ etaleBaseChange j :=
    MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ j (inferInstance : Etale j) trivial
  adj.sheafPullbackIso A X.smallEtaleTopology Y.smallEtaleTopology

def arithmeticPullbackConstant (f : X ⟶ Y) (M : A) :
    (arithmeticPullback f A).obj ((constantSheaf Y.smallEtaleTopology A).obj M) ≅
      (constantSheaf X.smallEtaleTopology A).obj M := by
  have : RepresentablyFlat (etaleBaseChange f) := flat_of_preservesFiniteLimits _
  have : (etaleBaseChange f).Final := final_of_representablyFlat _
  exact (etaleBaseChange f).sheafPullbackConstantSheafIso A _ _ M

abbrev sliceSheafEquiv (V : Y.Etale) :=
  (sliceEquiv V).sheafCongr (Y.smallEtaleTopology.over V) V.left.smallEtaleTopology A

def arithmeticPullbackOver (V : Y.Etale) (F : Sheaf Y.smallEtaleTopology A) :
    (arithmeticPullback V.hom A).obj F ≅ (sliceSheafEquiv A V).functor.obj (F.over V) := by
  let u : V.left.Etale ⥤ Y.Etale := MorphismProperty.Over.map ⊤ V.prop
  let ie : (sliceEquiv V).inverse ⋙ Over.forget V ≅ u := MorphismProperty.Over.iteratedSliceBackwardCompForgetIso V
  have : u.IsContinuous V.left.smallEtaleTopology Y.smallEtaleTopology := by
    have := Functor.isContinuous_comp (sliceEquiv V).inverse (Over.forget V) V.left.smallEtaleTopology
      (Y.smallEtaleTopology.over V) Y.smallEtaleTopology
    exact Functor.isContinuous_of_iso ie _ _
  let adj : u ⊣ etaleBaseChange V.hom := MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ V.hom V.prop trivial
  exact (adj.sheafPullbackIso A V.left.smallEtaleTopology Y.smallEtaleTopology).app F ≪≫
    ((Functor.sheafPushforwardContinuousComp' ie A V.left.smallEtaleTopology
      (Y.smallEtaleTopology.over V) Y.smallEtaleTopology).app F).symm

theorem locallyConstantSieve_arithmetic (F : Sheaf Y.smallEtaleTopology A) (P : ObjectProperty A)
    {U V : Y.Etale} (g : V ⟶ U) :
    F.locallyConstantSieve P U g ↔ ∃ M, P M ∧ Nonempty ((arithmeticPullback V.hom A).obj F ≅
      (constantSheaf V.left.smallEtaleTopology A).obj M) := by
  rw [F.locallyConstantSieve_apply P g]
  refine exists_congr fun M ↦ and_congr_right fun _ ↦ ?_
  let a := arithmeticPullbackOver A V F
  let b := (arithmeticPullbackOver A V ((constantSheaf Y.smallEtaleTopology A).obj M)).symm ≪≫
    arithmeticPullbackConstant A V.hom M
  exact ⟨fun ⟨e⟩ ↦ ⟨a ≪≫ (sliceSheafEquiv A V).functor.mapIso e ≪≫ b⟩,
    fun ⟨e⟩ ↦ ⟨(sliceSheafEquiv A V).fullyFaithfulFunctor.preimageIso (a.symm ≪≫ e ≪≫ b.symm)⟩⟩

theorem arithmeticPullback_locallyConstant (f : X ⟶ Y) (F : Sheaf Y.smallEtaleTopology A)
    {P : ObjectProperty A} (hF : F.IsLocallyConstantIn Y.smallEtaleTopology P) :
    ((arithmeticPullback f A).obj F).IsLocallyConstantIn X.smallEtaleTopology P := by
  let terminal : IsTerminal (baseObject X) := IsTerminal.ofUniqueHom (fun W ↦ toBase W) (fun _ g ↦ eq_toBase g)
  apply (((arithmeticPullback f A).obj F).isLocallyConstantIn_iff_of_isTerminal P terminal).mpr
  apply (covering_iff _).mpr
  intro x
  obtain ⟨V,g,y,hg,hy⟩ := (covering_iff _).mp ((F.isLocallyConstantIn_iff P).mp hF (baseObject Y)) (f x)
  obtain ⟨M,hM,⟨e⟩⟩ := (locallyConstantSieve_arithmetic A F P g).mp hg
  let W := (etaleBaseChange f).obj V
  have mem : x ∈ Set.range (pullback.snd V.hom f) := by
    rw [Scheme.Pullback.range_snd]
    rw [eq_toBase g] at hy
    exact ⟨y, hy⟩
  obtain ⟨z,hz⟩ := mem
  refine ⟨W,toBase W,z,(locallyConstantSieve_arithmetic A _ P _).mpr ?_,hz⟩
  let v := pullback.fst V.hom f
  have square := arithmeticPullbackSquare A f V.hom W.hom v pullback.condition.symm
  exact ⟨M,hM,⟨square.app F ≪≫ (arithmeticPullback v A).mapIso e ≪≫ arithmeticPullbackConstant A v M⟩⟩

section Coefficients
variable {R : Type} [CommRing R]

/-- The underlying abelian sheaf of the module-valued inverse image is the
abelian inverse image occurring in compact étale cohomology. -/
def arithmeticPullbackForget (f : X ⟶ Y) :
    sheafCompose Y.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}) ⋙
      arithmeticPullback f AddCommGrpCat.{0} ≅
    arithmeticPullback f (ModuleCat.{0} R) ⋙
      sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}) := by
  let U := forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}
  have : U.IsLeftAdjoint :=
    inferInstanceAs ((ModuleCat.restrictScalars.{0} (Int.castRingHom R) ⋙
      forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).IsLeftAdjoint)
  let adj := Adjunction.ofIsLeftAdjoint U
  have : U.rightAdjoint.IsRightAdjoint := adj.isRightAdjoint
  exact Functor.isoWhiskerRight (Sheaf.composeAndSheafifyIsoSheafCompose Y.smallEtaleTopology U).symm _ ≪≫
    (etaleBaseChange f).composeAndSheafifyCompSheafPullbackIso adj ≪≫
    Functor.isoWhiskerLeft _ (Sheaf.composeAndSheafifyIsoSheafCompose X.smallEtaleTopology U)

end Coefficients
end DimensionGrowth.EtaleCompactSections
