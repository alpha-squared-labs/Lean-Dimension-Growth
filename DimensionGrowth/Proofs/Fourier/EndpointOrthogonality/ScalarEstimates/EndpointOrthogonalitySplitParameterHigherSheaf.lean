/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySplitEtaleTest
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityNaturalHigherPresheaf
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySplitEtaleTest

/-! Global classes on a geometric model inject into the actual ordinary
higher image of a constant family whenever every nonempty étale parameter
test has a section over the ground scheme. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
local notation "J" X:arg => Scheme.smallEtaleTopology X
local notation "pb" f:arg => arithmeticPullback f Ab

variable {B Y S : Scheme.{0}} (t : Y ⟶ B) (g : S ⟶ B)
local notation "p" => pullback.snd t g
local notation "f" => pullback.fst t g
variable (G : Sheaf Y.smallEtaleTopology Ab) (n : ℕ)
local notation "A" => AddCommGrpCat.of (G.H'.{0} n (baseObject Y))
local notation "P" => (etaleBaseChange (p)).op ⋙ ((pb (f)).obj G).cohomologyPresheaf n

private def parameterClassPresheaf : (Functor.const S.Etaleᵒᵖ).obj (A) ⟶ P where
  app V := splitEtale_testMap (f) ((etaleBaseChange (p)).obj V.unop) G n
  naturality V W i := by
    change 𝟙 _ ≫ _ = _ ≫ _
    rw [Category.id_comp]
    exact (splitEtale_testMap_restrict (f) _ G n ((etaleBaseChange (p)).map i.unop)).symm

variable (sections : ∀ (V : S.Etale), Nonempty V.left → ∃ h : B ⟶ V.left, h ≫ V.hom ≫ g = 𝟙 _)

include sections in
private theorem parameterClass_test_injective (V : S.Etale) (ne : Nonempty V.left) :
    Function.Injective ((parameterClassPresheaf t g G n).app (op V)) := by
  obtain ⟨h,hw⟩ := sections V ne
  let s : Y ⟶ pullback t g := pullback.lift (𝟙 _) (t ≫ h ≫ V.hom) (by simp [hw])
  let l : Y ⟶ ((etaleBaseChange (p)).obj V).left :=
    pullback.lift (t ≫ h) s (show (t ≫ h) ≫ V.hom = s ≫ (p) by simp [s])
  exact splitEtale_testMap_injective (f) _ G n s (pullback.lift_fst ..) l (pullback.lift_snd ..)

include sections in
private theorem parameterClass_locallyInjective :
    Presheaf.IsLocallyInjective (J S) (parameterClassPresheaf t g G n) := by
  constructor
  intro V x y hxy
  apply (covering_iff _).mpr
  intro x₀
  have same : x = y := parameterClass_test_injective t g G n sections V.unop ⟨x₀⟩ hxy
  subst y
  exact ⟨V.unop,𝟙 _,x₀,rfl,rfl⟩

local notation "D" => Functor.const S.Etaleᵒᵖ
local notation "ev" => (evaluation Y.Etaleᵒᵖ Ab).obj (op (baseObject Y))
local notation "W" => (Functor.whiskeringLeft _ _ Ab).obj (etaleBaseChange (p)).op
local notation "coh" Z:arg => Sheaf.cohomologyPresheafFunctor.{0} (J Z) n

private def parameterClassPresheafTransformation :
    ((coh Y) ⋙ (ev)) ⋙ (D) ⟶ (pb (f)) ⋙ (coh (pullback t g)) ⋙ (W) where
  app F := parameterClassPresheaf t g F n
  naturality {F G} u := by
    have := pullbackAbelianFiniteLimits (f)
    apply NatTrans.ext
    funext V
    exact Sheaf.H'.pullback_naturality (pb (f)) ((etaleBaseChange (f)).freeYonedaSheafToSheafPullback _ _)
      u n (terminalTestMap (f) ((etaleBaseChange (p)).obj V.unop))

/-- Extension of absolute cohomology classes to the higher direct image of
the constant family, natural in the complete coefficient sheaf. -/
@[no_expose] def splitParameterHigherTransformation :
    Sheaf.functorH.{0} (J Y) n ⋙ constantSheaf (J S) Ab ⟶
      (pb (f)) ⋙ (abelianEtalePush (p)).rightDerived n :=
  Functor.whiskerRight (Sheaf.cohomologyPresheafEvaluationIsoFunctorH (J Y) n (sectionTerminal Y)).inv
      (constantSheaf (J S) Ab) ≫
    Functor.whiskerRight (parameterClassPresheafTransformation t g n) (presheafToSheaf (J S) Ab) ≫
    Functor.whiskerLeft (pb (f)) (etaleHigherCohomologyPresheafComparison (p) n).inv

/-- The constant sheaf of absolute cohomology classes maps to the actual
higher direct image of the pullback family. -/
@[no_expose] def splitParameter_higherMap :
    (constantSheaf (J S) Ab).obj (AddCommGrpCat.of (Sheaf.H.{0} G n)) ⟶
      ((abelianEtalePush (p)).rightDerived n).obj ((pb (f)).obj G) :=
  (splitParameterHigherTransformation t g n).app G

include sections in
/-- This map is injective as a sheaf over the whole parameter scheme as
soon as the nonempty étale tests admit sections over the ground scheme. -/
theorem splitParameter_higherMap_mono : Mono (splitParameter_higherMap t g G n) := by
  have := (Presheaf.isLocallyInjective_presheafToSheaf_map_iff (J S) (parameterClassPresheaf t g G n)).mpr
    (parameterClass_locallyInjective t g G n sections)
  have := Sheaf.mono_of_isLocallyInjective ((presheafToSheaf (J S) Ab).map (parameterClassPresheaf t g G n))
  change Mono ((constantSheaf (J S) Ab).map (G.cohomologyPresheafObjIsoH n (sectionTerminal Y)).inv ≫
    (presheafToSheaf (J S) Ab).map (parameterClassPresheaf t g G n) ≫
    (etaleHigherCohomologyPresheafComparison (p) n).inv.app ((pb (f)).obj G))
  infer_instance

end DimensionGrowth.EndpointOrthogonality
