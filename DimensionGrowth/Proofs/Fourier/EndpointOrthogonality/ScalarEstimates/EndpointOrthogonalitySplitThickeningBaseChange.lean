/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityThickeningEtaleSheets
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityEtaleParameterHigherImage
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperBaseChangeFibre

/-! A split surjective closed immersion and its retraction give inverse
equivalences of small étale sheaf categories. This supplies base change
in every degree for a split thickening of the parameter. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local instance {S T : Scheme.{0}} (g : S ⟶ T) : MorphismProperty.HasPullbacksAlong (@Etale) g where
  hasPullback _ _ := inferInstance
local instance {S T : Scheme.{0}} (g : S ⟶ T) : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale) g where
  of_isPullback := MorphismProperty.IsStableUnderBaseChange.of_isPullback

def thickeningSiteId (X : Scheme.{0}) : etaleBaseChange (𝟙 X) ≅ 𝟭 X.Etale :=
  NatIso.ofComponents (fun U ↦ MorphismProperty.Over.isoMk (asIso (pullback.fst U.hom (𝟙 X))) (by
    simpa using pullback.condition (f := U.hom) (g := 𝟙 X))) (fun {U V} h ↦ by
    apply MorphismProperty.Over.Hom.ext
    exact pullback.lift_fst ..)

variable {X Y : Scheme.{0}} (i : X ⟶ Y) (g : Y ⟶ X) (sec : i ≫ g = 𝟙 X)
  [IsClosedImmersion i] [Surjective i] (Λ : Type) [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ
local notation:max "pf" f:arg => EtaleBaseChange.push f Λ
local notation:max "pb" f:arg => arithmeticPullback f M

/-- The two direct images are inverse equivalences, also on nonreduced schemes. -/
def splitThickeningPushEquivalence : Sheaf X.smallEtaleTopology M ≌ Sheaf Y.smallEtaleTopology M := by
  let F := etaleBaseChange i
  let G := etaleBaseChange g
  have : F.Full := ⟨fun {A B} ↦ (thickeningEtale_map_bijective i A B).surjective⟩
  have : F.Faithful := ⟨fun {A B} ↦ (thickeningEtale_map_bijective i A B).injective⟩
  let e : G ⋙ F ≅ 𝟭 _ :=
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) i g (𝟙 X) sec.symm).symm ≪≫ thickeningSiteId X
  let a : F ⋙ G ≅ 𝟭 _ := Functor.fullyFaithfulCancelRight F
    (Functor.associator F G F ≪≫ Functor.isoWhiskerLeft F e ≪≫ F.rightUnitor ≪≫ F.leftUnitor.symm)
  exact CategoryTheory.Equivalence.mk (pf i) (pf g)
    ((Functor.sheafPushforwardContinuousComp' e M _ _ _) ≪≫ Functor.sheafPushforwardContinuousId M _).symm
    ((Functor.sheafPushforwardContinuousComp' a M _ _ _) ≪≫ Functor.sheafPushforwardContinuousId M _)

/-- Pullback along the retraction is direct image along the closed immersion. -/
def splitThickeningPullbackIso : pb g ≅ pf i :=
  ((etaleBaseChange g).sheafAdjunctionContinuous M _ _).leftAdjointUniq
    (splitThickeningPushEquivalence i g sec Λ).toAdjunction

def thickeningPushComp {A B C : Scheme.{0}} (a : A ⟶ B) (b : B ⟶ C)
    (c : A ⟶ C) (eq : a ≫ b = c) : pf a ⋙ pf b ≅ pf c := by
  let e : etaleBaseChange b ⋙ etaleBaseChange a ≅ etaleBaseChange c :=
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) a b c eq.symm).symm
  exact Functor.sheafPushforwardContinuousComp' e M _ _ _

def derivedPrecompEquivalence {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Abelian A] [Abelian B] [Abelian C] [EnoughInjectives A] [EnoughInjectives B]
    (U : A ⥤ B) [U.IsEquivalence] [U.Additive] (V : B ⥤ C) [V.Additive] (F : A) (d : ℕ) :
    ((U ⋙ V).rightDerived d).obj F ≅ (V.rightDerived d).obj (U.obj F) := by
  let I := InjectiveResolution.of F
  let J : InjectiveResolution (U.obj F) := {
    cocomplex := (U.mapHomologicalComplex _).obj I.cocomplex
    injective n := U.injective_obj (I.cocomplex.X n)
    ι := (singleMapHomologicalComplex U _ _).inv.app F ≫ (U.mapHomologicalComplex _).map I.ι }
  exact I.isoRightDerivedObj (U ⋙ V) d ≪≫ (J.isoRightDerivedObj V d).symm

variable {V : Scheme.{0}} (p : V ⟶ X)
variable {Z : Scheme.{0}} {a : Z ⟶ V} {b : Z ⟶ Y}

def splitThickeningSquareHigherIso (sq : IsPullback a b p g)
    (F : Sheaf V.smallEtaleTopology M) (d : ℕ) :
    (pb g).obj (((pf p).rightDerived d).obj F) ≅
      ((pf b).rightDerived d).obj ((pb a).obj F) := by
  let j : V ⟶ Z := sq.lift (𝟙 V) (p ≫ i) (by simp [sec])
  have ja : j ≫ (a) = 𝟙 V := sq.lift_fst ..
  have jb : j ≫ (b) = p ≫ i := sq.lift_snd ..
  have square : IsPullback j p (b) i := by
    apply IsPullback.of_right (h₁₂ := a) (h₂₂ := g) _ jb sq
    rw [ja,sec]
    exact IsPullback.of_id_fst
  have : IsClosedImmersion j := MorphismProperty.of_isPullback (P := @IsClosedImmersion) square.flip inferInstance
  have : Surjective j := MorphismProperty.of_isPullback (P := @Surjective) square.flip inferInstance
  have : (pf i).IsEquivalence := (splitThickeningPushEquivalence i g sec Λ).isEquivalence_functor
  have : (pf j).IsEquivalence := (splitThickeningPushEquivalence j (a) ja Λ).isEquivalence_functor
  let e := thickeningPushComp Λ p i (p ≫ i) rfl ≪≫ (thickeningPushComp Λ j (b) (p ≫ i) jb).symm
  exact (splitThickeningPullbackIso i g sec Λ).app _ ≪≫
    (EtaleBaseChange.exactPostcomp (pf p) (pf i) ((pf j) ⋙ (pf b)) e d).app F ≪≫
    derivedPrecompEquivalence (pf j) (pf b) F d ≪≫
    ((pf b).rightDerived d).mapIso ((splitThickeningPullbackIso j (a) ja Λ).app F).symm

local notation "a" => pullback.fst p g
local notation "b" => pullback.snd p g

/-- The higher direct image on the thick parameter is the pullback of the
original higher direct image, for arbitrary coefficients and in every degree. -/
def splitThickeningHigherIso (F : Sheaf V.smallEtaleTopology M) (d : ℕ) :
    (pb g).obj (((pf p).rightDerived d).obj F) ≅
      ((pf b).rightDerived d).obj ((pb a).obj F) :=
  splitThickeningSquareHigherIso i g sec Λ p (IsPullback.of_hasPullback p g) F d

end DimensionGrowth.EndpointOrthogonality
