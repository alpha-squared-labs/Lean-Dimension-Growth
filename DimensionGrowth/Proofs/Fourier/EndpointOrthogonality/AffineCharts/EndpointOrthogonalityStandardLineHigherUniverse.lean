/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineGeometricFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleStacksSiteCohomology
public import TauCeti.CategoryTheory.Sites.Homology
public import TauCeti.CategoryTheory.Sites.Continuous
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.CompositeRightDerivedFunctors

/-! Higher étale direct images in the two abelian coefficient universes.
The Stacks comparison of composite right derived functors, together with the
small étale coefficient lift, gives a natural comparison on higher images. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleSiteComparison
open Stacks.Cohomology.CoefficientLift Stacks.Cohomology.CompositeRightDerived
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "L" X:arg => sheafCompose (Scheme.smallEtaleTopology X) AddCommGrpCat.uliftFunctor.{1,0}
local notation "A" => AddCommGrpCat.{1}
local instance largeSheafify (X : Scheme.{0}) : HasSheafify X.smallEtaleTopology A :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance largeInjectives (X : Scheme.{0}) : EnoughInjectives (Sheaf X.smallEtaleTopology A) :=
  Sheaf.enoughInjectives_of_small.{1,1,0,1,2} _ _
local instance liftSheafification (X : Scheme.{0}) :
    X.smallEtaleTopology.PreservesSheafification AddCommGrpCat.uliftFunctor.{1,0} :=
  (smallEtaleCoefficientLiftProperties X).1
local instance liftInjectives (X : Scheme.{0}) : (L X).PreservesInjectiveObjects :=
  (smallEtaleCoefficientLiftProperties X).2
local instance liftLimits (X : Scheme.{0}) : PreservesFiniteLimits (L X) :=
  uliftSheafCompose_preservesFiniteLimits.{0,1} _
local instance liftColimits (X : Scheme.{0}) : PreservesFiniteColimits (L X) :=
  uliftSheafCompose_preservesFiniteColimits.{0,1} _
local instance liftAdditive (X : Scheme.{0}) : (L X).Additive := ⟨by intros; rfl⟩
variable {X Y : Scheme.{0}} (p : X ⟶ Y)
local notation "P" => (etaleBaseChange p).sheafPushforwardContinuous A Y.smallEtaleTopology X.smallEtaleTopology
local instance largePushAdditive : (P).Additive := ⟨by intros; rfl⟩

/-- For every scheme map the coefficient universe comparison is natural on the
full higher direct image sheaf on the small étale site. -/
def smallEtaleHigherCoefficientLift (d : ℕ) :
    (abelianEtalePush p).rightDerived d ⋙ (L Y) ≅ (L X) ⋙ (P).rightDerived d :=
  EtaleBaseChange.exactPostcomp (abelianEtalePush p) (L Y) ((L X) ⋙ (P)) (Iso.refl _) d ≪≫
    compRightDerivedNatIso (L X) (P) d

/-- The higher direct images with original small coefficients vanish exactly
when their counterparts in the Stacks coefficient universe vanish. -/
theorem smallEtaleHigher_lift_zero_iff (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{0}) (d : ℕ) :
    IsZero (((abelianEtalePush p).rightDerived d).obj F) ↔
      IsZero (((P).rightDerived d).obj ((L X).obj F)) := by
  let e := (smallEtaleHigherCoefficientLift p d).app F
  constructor
  · intro h
    exact ((L Y).map_isZero h).of_iso e.symm
  · intro h
    have z := h.of_iso e
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (L Y).map_injective
    exact z.eq_of_src _ _

variable {Λ : Type} [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ
local notation "U" X:arg => sheafCompose (Scheme.smallEtaleTopology X) (forget₂ M AddCommGrpCat.{0})
local instance forgetSheafHomology (S : Scheme.{0}) : (U S).PreservesHomology :=
  ((Functor.exact_tfae (U S)).out 1 3).mp (fun C h ↦ EtaleLinearHom.shortExact_underlyingAbelian C h)

/-- Acyclic resolutions yield the sheafification of the presheaf of higher
sections, as in Tau Ceti's `sheafPushforwardContinuousHomologyIsoSheafify`. -/
def pushAcyclicHomology {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{0}}
    {D : CochainComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{0}) ℕ}
    (m : F ⟶ D.X 0) [Mono m] (w : m ≫ D.d 0 1 = 0)
    (h₀ : (ShortComplex.mk m (D.d 0 1) w).Exact) (hd : ∀ j, D.ExactAt (j+1))
    (hv : ∀ V j t, Subsingleton ((D.X j).H' (t+1) V)) (d : ℕ) :
    (((abelianEtalePush p).mapHomologicalComplex _).obj D).homology d ≅
      (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{0}).obj
        ((etaleBaseChange p).op ⋙ F.cohomologyPresheaf d) := by
  let W := (Functor.whiskeringLeft _ _ AddCommGrpCat.{0}).obj (etaleBaseChange p).op
  exact (Y.smallEtaleTopology.homologyFunctorIsoSheafify AddCommGrpCat.{0} _ d).app _ ≪≫
    (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{0}).mapIso
      ((HomologicalComplex.homologyFunctor _ _ d).mapIso
        ((Functor.mapHomologicalComplexCompIso (Iso.refl _) _).app D ≪≫
          (NatIso.mapHomologicalComplex
            ((etaleBaseChange p).sheafPushforwardContinuousCompSheafToPresheafIso
              AddCommGrpCat.{0} Y.smallEtaleTopology X.smallEtaleTopology) _).app D ≪≫
          ((Functor.mapHomologicalComplexCompIso (Iso.refl _) _).app D).symm) ≪≫
        (W.mapHomologicalComplexCompHomologyFunctorIso _ d).app _ ≪≫
        W.mapIso (Sheaf.H'.homologyIsoCohomologyPresheaf m w h₀ hd hv d))

/-- Forgetting module coefficients commutes with every higher direct image
on the small étale site. The underlying resolution is acyclic on every étale
object, as required for the sheafification of the cohomology presheaf. -/
def moduleHigherUnderlyingIso (F : Sheaf X.smallEtaleTopology M) (d : ℕ) :
    (U Y).obj (((EtaleBaseChange.push p Λ).rightDerived d).obj F) ≅
      ((abelianEtalePush p).rightDerived d).obj ((U X).obj F) := by
  let I := InjectiveResolution.of F
  let C := ((EtaleBaseChange.push p Λ).mapHomologicalComplex _).obj I.cocomplex
  let D := ((U X).mapHomologicalComplex _).obj I.cocomplex
  let m : (U X).obj F ⟶ D.X 0 := (U X).map (I.ι.f 0)
  have : Mono m := (U X).map_mono (I.ι.f 0)
  have w : m ≫ D.d 0 1 = 0 := by
    change (U X).map _ ≫ (U X).map _ = 0
    rw [← Functor.map_comp, I.ι_f_zero_comp_complex_d, Functor.map_zero]
  have h₀ : (ShortComplex.mk m (D.d 0 1) w).Exact := I.exact₀.map (U X)
  have hd (j : ℕ) : D.ExactAt (j+1) := (I.cocomplex_exactAt_succ j).map (U X)
  let e := pushAcyclicHomology p m w h₀ hd
    (fun V j t ↦ injectiveModuleUnderlying_acyclic Λ (I.cocomplex.X j) t V) d
  let J := InjectiveResolution.of ((U X).obj F)
  let v := pushAcyclicHomology p (J.ι.f 0) J.ι_f_zero_comp_complex_d J.exact₀ J.cocomplex_exactAt_succ
    (fun _ _ _ ↦ CategoryTheory.Abelian.Ext.subsingleton_of_injective _ _ _) d
  exact (U Y).mapIso (I.isoRightDerivedObj (EtaleBaseChange.push p Λ) d) ≪≫
    ((C.sc d).mapHomologyIso (U Y)).symm ≪≫ e ≪≫
    v.symm ≪≫ (J.isoRightDerivedObj (abelianEtalePush p) d).symm

/-- The original module higher image vanishes if and only if the
large-universe abelian higher image of the lifted underlying sheaf vanishes. -/
theorem moduleHigher_largeAbelian_zero_iff (F : Sheaf X.smallEtaleTopology M) (d : ℕ) :
    IsZero (((EtaleBaseChange.push p Λ).rightDerived d).obj F) ↔
      IsZero (((P).rightDerived d).obj ((L X).obj ((U X).obj F))) := by
  rw [← smallEtaleHigher_lift_zero_iff]
  let e := moduleHigherUnderlyingIso p F d
  constructor
  · intro h
    exact ((U Y).map_isZero h).of_iso e.symm
  · intro h
    have z := h.of_iso e
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (U Y).map_injective
    exact z.eq_of_src _ _

end DimensionGrowth.EndpointOrthogonality
