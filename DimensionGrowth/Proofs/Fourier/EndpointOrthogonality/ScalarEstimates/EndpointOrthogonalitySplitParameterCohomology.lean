/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointProjectiveImage
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierPicard
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback

/-! Actual cohomological retractions under a scheme morphism with a section.
No proper base change is required. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
local notation "Zc" => AddCommGrpCat.of (ULift.{0} ℤ)
local notation "pb" f:arg => arithmeticPullback f Ab

private def identityAbelianPullback (V : Scheme.{0}) : pb (𝟙 V) ≅ 𝟭 _ := by
  let e : openSite (𝟙 V) ≅ 𝟭 V.Etale := NatIso.ofComponents (fun U ↦
    MorphismProperty.Over.isoMk (Iso.refl U.left) (by
      change 𝟙 U.left ≫ U.hom = U.hom ≫ 𝟙 V
      exact (Category.id_comp U.hom).trans (Category.comp_id U.hom).symm)) (fun m ↦ by
      apply (Scheme.Etale.forget V ⋙ Over.forget V).map_injective
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  exact arithmeticPullbackOpenRestriction Ab (𝟙 V) ≪≫ Functor.sheafPushforwardContinuousId' e _ _

local notation "coh" G:arg d:arg => AddCommGrpCat.of (Sheaf.H.{0} G d)

private def cohomologyRetraction {C D : Type 1} [Category.{0} C] [Category.{0} D]
    {J : GrothendieckTopology C} {L : GrothendieckTopology D}
    [HasSheafify J Ab] [HasSheafify L Ab] [HasExt.{0} (Sheaf J Ab)] [HasExt.{0} (Sheaf L Ab)]
    (T : Sheaf J Ab ⥤ Sheaf L Ab) (U : Sheaf L Ab ⥤ Sheaf J Ab)
    [T.Additive] [U.Additive] [PreservesFiniteLimits T] [PreservesFiniteLimits U]
    [PreservesFiniteColimits T] [PreservesFiniteColimits U] (e : T ⋙ U ≅ 𝟭 _)
    (c : T.obj ((constantSheaf J Ab).obj Zc) ≅ (constantSheaf L Ab).obj Zc)
    (G : Sheaf J Ab) (d : ℕ) : Retract (coh G d) (coh (T.obj G) d) := by
  let a := (e.app ((constantSheaf J Ab).obj Zc)).inv ≫ U.map c.hom
  let m := Sheaf.H.pullback T c.inv G d
  let r := (Sheaf.H.map (e.hom.app G) d).comp (Sheaf.H.pullback U a (T.obj G) d)
  refine ⟨AddCommGrpCat.ofHom m,AddCommGrpCat.ofHom r,?_⟩
  ext x
  change Sheaf.H.map (e.hom.app G) d (Sheaf.H.pullback U a _ d (Sheaf.H.pullback T c.inv G d x)) = x
  rw [← Sheaf.H.pullback_comp_apply,Sheaf.H.map_app_pullback]
  have h : (a ≫ U.map c.inv) ≫ e.hom.app _ = 𝟙 _ := by simp [a]
  rw [h]
  exact Sheaf.H.pullback_id_apply G d x

variable {X Y : Scheme.{0}} (f : X ⟶ Y) (s : Y ⟶ X) (w : s ≫ f = 𝟙 Y)

/-- A split map of schemes gives a retraction of its two pullback functors. -/
@[no_expose] def splitParameter_pullbackIso : pb f ⋙ pb s ≅ 𝟭 _ :=
  (arithmeticPullbackComp Ab s f).symm ≪≫ eqToIso (congrArg (fun p ↦ pb p) w) ≪≫ identityAbelianPullback Y

include w in
/-- Pullback in cohomology on the small étale site makes each original
cohomology group an additive direct summand on any split extension. -/
@[no_expose] def splitParameter_cohomologyRetract
    (G : Sheaf Y.smallEtaleTopology Ab) (d : ℕ) : Retract (coh G d) (coh ((pb f).obj G) d) := by
  have := pullbackAbelianFiniteLimits f
  have := pullbackAbelianFiniteLimits s
  exact cohomologyRetraction (pb f) (pb s) (splitParameter_pullbackIso f s w)
    (arithmeticPullbackConstant Ab f Zc) G d

local notation "const" X:arg A:arg => (constantSheaf (Scheme.smallEtaleTopology X) Ab).obj A

include w in
/-- All constant coefficient groups have a split pullback in every degree
along the given retraction of schemes. -/
@[no_expose] def splitParameter_constantRetract (A : Ab) (d : ℕ) :
    Retract (coh (const Y A) d) (coh (const X A) d) :=
  (splitParameter_cohomologyRetract f s w _ d).trans (Retract.ofIso
    ((Sheaf.functorH.{0} X.smallEtaleTopology d).mapIso (arithmeticPullbackConstant Ab f A)))

end DimensionGrowth.EndpointOrthogonality
