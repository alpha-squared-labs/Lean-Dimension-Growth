/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleSpecializationCone
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientEpimorphisms
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierPointedAffine
public import Mathlib.Algebra.Homology.SingleHomology
public import TauCeti.CategoryTheory.Sites.Homology

/-! SGA 7 I, Exposé I, §2. On the scheme over the integral closure of
the trait in the geometric generic field, write j and i for the maps
from the geometric generic and special fibres. The nearby cycle complex
is i* Rj_* j* F. The vanishing cycle complex is the cone of the unit
from i* F in degree zero. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleSpecialization
namespace DimensionGrowth.EtaleNearbyCycles
set_option quotPrecheck false
variable {R : Type} [CommRing R] {X U Z : Scheme.{0}} (j : U ⟶ X) (i : Z ⟶ X)
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))

local notation "ModR" => ModuleCat.{0} R
local notation "ip" => arithmeticPullback i (ModuleCat.{0} R)
local notation "jp" => arithmeticPullback j (ModuleCat.{0} R)
local notation "jstar" => (etaleBaseChange j).sheafPushforwardContinuous (ModuleCat.{0} R) X.smallEtaleTopology U.smallEtaleTopology

/-- Exactness of inverse image for small étale module sheaves. -/
theorem pullback_finiteLimits : PreservesFiniteLimits (arithmeticPullback i (ModuleCat.{0} R)) where
  preservesFiniteLimits _ _ _ := ⟨fun {_} ↦ { preserves {_} hc := ⟨by
    apply (EtaleLinearHom.geometricStalks_conservative (X:=Z) (R:=R)).jointlyReflectsLimit
    intro x
    apply Classical.choice
    let z := EtaleCompactSections.geometricPoint x
    exact ⟨IsLimit.mapConeEquiv (arithmeticPullbackStalk i ModR z).symm
      (isLimitOfPreserves (Scheme.pointSmallEtale (z ≫ i)).sheafFiber hc)⟩⟩ }⟩

/-- The local nearby cycle complex at finite coefficient level. -/
def nearby : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} R)) ℤ :=
  ((ip).mapHomologicalComplex (.up ℤ)).obj (directImageComplex j ((jp).obj F))

/-- Its cohomology sheaves are the restrictions of the actual higher
direct images along j. -/
def nearbyCohomology (q : ℕ) :
    (nearby j i F).homology q ≅ (ip).obj (((jstar).rightDerived q).obj ((jp).obj F)) := by
  let K := directImageComplex j ((jp).obj F)
  have := pullback_finiteLimits (R:=R) i
  exact ((K.sc q).mapHomologyIso (ip)) ≪≫ (ip).mapIso (directImageHomology j ((jp).obj F) q).symm

/-- The adjunction F → j_* j* F followed by the injection into the
resolution. The same resolution computes all cohomology sheaves. -/
def unitNat :
    (CochainComplex.single₀ _).obj F ⟶ ((jstar).mapHomologicalComplex _).obj
      (InjectiveResolution.of ((jp).obj F)).cocomplex :=
  let G := (jp).obj F
  let I := InjectiveResolution.of G
  let adj := (etaleBaseChange j).sheafAdjunctionContinuous ModR X.smallEtaleTopology U.smallEtaleTopology
  (CochainComplex.single₀ _).map (adj.unit.app F) ≫
    ((singleMapHomologicalComplex (jstar) (.up ℕ) 0).inv.app G) ≫
    ((jstar).mapHomologicalComplex _).map I.ι

/-- Specialization from the restricted coefficients in degree zero to nearby cycles. -/
def specialization :
    ((single _ (.up ℤ) 0).obj ((ip).obj F)) ⟶ nearby j i F :=
  (singleMapHomologicalComplex (ip) (.up ℤ) 0).inv.app F ≫
    ((ip).mapHomologicalComplex _).map
      ((extendSingleIso ComplexShape.embeddingUpNat F 0 0 rfl).inv ≫ extendMap (unitNat j F) _)

def vanishing : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} R)) ℤ :=
  CochainComplex.mappingCone (specialization j i F)

attribute [local instance] HasDerivedCategory.standard

/-- In positive degrees the canonical map from nearby to vanishing cycles
is an isomorphism of sheaves on the special fibre (SGA 7 I, Exposé I, 2.6). -/
theorem positive_comparison (q : ℤ) (hq : 0 < q) :
    IsIso (homologyMap (CochainComplex.mappingCone.inr (specialization j i F)) q) := by
  let a := specialization j i F
  let D := Sheaf Z.smallEtaleTopology (ModuleCat.{0} R)
  let T := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle a)
  have hT := DerivedCategory.mappingCone_triangle_distinguished a
  have vanish (k : ℤ) (hk : k ≠ 0) : IsZero ((DerivedCategory.homologyFunctor D k).obj T.obj₁) :=
    (isZero_single_obj_homology (.up ℤ) 0 ((ip).obj F) k hk).of_iso
      ((DerivedCategory.homologyFunctorFactors D k).app _)
  have epi := (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT q (q+1)).mpr
    ((vanish (q+1) (by omega)).eq_of_tgt _ _)
  have mono := (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT q).mpr
    ((vanish q hq.ne').eq_of_src _ _)
  let g := CochainComplex.mappingCone.inr a
  apply ((MorphismProperty.isomorphisms D).arrow_mk_iso_iff
    (Arrow.isoMk' ((DerivedCategory.homologyFunctor D q).map (DerivedCategory.Q.map g))
      (homologyMap g q) ((DerivedCategory.homologyFunctorFactors D q).app _)
      ((DerivedCategory.homologyFunctorFactors D q).app _)
      (DerivedCategory.homologyFunctorFactors_hom_naturality g q).symm)).mp
  exact isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor D q).map T.mor₂)

/-- Vanishing-cycle sheaves in positive degrees computed by restriction of
the higher direct images along the geometric generic inclusion. -/
def positiveCohomology (q : ℕ) (hq : 0 < q) :
    (vanishing j i F).homology q ≅ (ip).obj (((jstar).rightDerived q).obj ((jp).obj F)) := by
  have := positive_comparison j i F q (by exact_mod_cast hq)
  exact (asIso (homologyMap (CochainComplex.mappingCone.inr (specialization j i F)) (q:ℤ))).symm ≪≫
    nearbyCohomology j i F q

/-- The presheaf on geometric étale neighbourhoods used in SGA 7 I,
2.3. The sections in each degree come from the same resolution on U. -/
def neighbourhoodCohomology (q : ℕ) : X.Etaleᵒᵖ ⥤ ModuleCat.{0} R :=
  let I := InjectiveResolution.of ((jp).obj F)
  let K := ((jstar).mapHomologicalComplex _).obj I.cocomplex
  (((sheafToPresheaf X.smallEtaleTopology ModR).mapHomologicalComplex _).obj K).homology q

/-- At V the presheaf computes the actual derived sections over V ×_X U. -/
def neighbourhoodSections (V : X.Etale) (q : ℕ) :
    (neighbourhoodCohomology j F q).obj (.op V) ≅
      ((((sheafSections U.smallEtaleTopology ModR).obj (.op ((etaleBaseChange j).obj V))).rightDerived q).obj
        ((jp).obj F)) := by
  let I := InjectiveResolution.of ((jp).obj F)
  let K := ((jstar).mapHomologicalComplex _).obj I.cocomplex
  let L := ((sheafToPresheaf X.smallEtaleTopology ModR).mapHomologicalComplex _).obj K
  let E := (evaluation X.Etaleᵒᵖ ModR).obj (.op V)
  let G := (sheafSections U.smallEtaleTopology ModR).obj (.op ((etaleBaseChange j).obj V))
  exact ((L.sc q).mapHomologyIso E).symm ≪≫ (I.isoRightDerivedObj G q).symm

/-- The geometric stalk of nearby cycles is the filtered colimit of the
cohomologies of the inverse images of all pointed étale neighbourhoods. -/
def nearbyStalk {Ω : Type} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Z) (q : ℕ) :
    (Scheme.pointSmallEtale z).sheafFiber.obj ((nearby j i F).homology q) ≅
      (Scheme.pointSmallEtale (z ≫ i)).presheafFiber.obj (neighbourhoodCohomology j F q) := by
  let P := Scheme.pointSmallEtale z
  let Q := Scheme.pointSmallEtale (z ≫ i)
  let I := InjectiveResolution.of ((jp).obj F)
  let K := ((jstar).mapHomologicalComplex _).obj I.cocomplex
  exact P.sheafFiber.mapIso (nearbyCohomology j i F q) ≪≫
    (arithmeticPullbackStalk i ModR z).app _ ≪≫
    Q.sheafFiber.mapIso (I.isoRightDerivedObj (jstar) q ≪≫
      (X.smallEtaleTopology.homologyFunctorIsoSheafify ModR _ q).app K) ≪≫
    (Q.presheafToSheafCompSheafFiberIso _).app _

/-- For the affine Lefschetz step only the affine pointed étale
neighbourhoods of z are needed. -/
def affineNearbyStalk {Ω : Type} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Z) (q : ℕ) :
    (Scheme.pointSmallEtale z).sheafFiber.obj ((nearby j i F).homology q) ≅
      colimit ((affinePointedEtale (z ≫ i)).ι.op ⋙
        (Functor.Elements.π (Scheme.pointSmallEtale (z ≫ i)).fiber).op ⋙ neighbourhoodCohomology j F q) :=
  nearbyStalk j i F z q ≪≫ (Functor.Final.colimitIso (affinePointedEtale (z ≫ i)).ι.op _).symm

/-- Local vanishing follows as soon as the cohomology of each pulled-back
affine neighbourhood vanishes in the given degree. -/
theorem nearbyStalk_zero_of_affine {Ω : Type} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Z) (q : ℕ)
    (vanish : ∀ V : (affinePointedEtale (z ≫ i)).FullSubcategory,
      IsZero (((((sheafSections U.smallEtaleTopology ModR).obj (.op ((etaleBaseChange j).obj V.obj.obj))).rightDerived q).obj
        ((jp).obj F)))) : IsZero ((Scheme.pointSmallEtale z).sheafFiber.obj ((nearby j i F).homology q)) := by
  apply IsZero.of_iso _ (affineNearbyStalk j i F z q)
  apply (IsZero.iff_id_eq_zero _).mpr
  apply colimit.hom_ext
  intro V
  exact ((vanish V.unop).of_iso (neighbourhoodSections j F V.unop.obj.obj q)).eq_of_src _ _

/-- On a family over a geometric trait, take the two actual scheme-theoretic
fibres at the specified geometric points. -/
abbrev fibreVanishing {S : Scheme.{0}} (f : X ⟶ S) {Ω κ : Type} [Field Ω] [Field κ]
    (η : Spec (.of Ω) ⟶ S) (s : Spec (.of κ) ⟶ S) :=
  vanishing (pullback.fst f η) (pullback.fst f s) F

end DimensionGrowth.EtaleNearbyCycles
