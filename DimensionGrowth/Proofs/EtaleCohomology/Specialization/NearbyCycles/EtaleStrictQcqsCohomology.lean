/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictQcqsRefinement
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictDerivedSections
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineInverseUniverse
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyCohomologyBound
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientFrobenius
public import StacksFrontier.Homology.CompositeCollapse

/-! Étale cohomology of the strict localization of a qcqs morphism.
Acyclicity on every étale neighbourhood descends to the strict localization
in the original module coefficient universe. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
namespace DimensionGrowth.EtaleBaseChange
open EtaleCompactSections Stacks.EtaleCohomology
attribute [local instance] isGrothendieckAbelian_sheaf_smallEtale_objectUniverse IsCofiltered.nonempty
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {S X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
local notation "Ab" => AddCommGrpCat.{1}
local notation "D" => strictFibreDiagram s f
local notation "C" => (Over.pullback f).mapCone (chartOverCone s)
local notation "w" => (C).pt.hom
local notation "W" i:arg => ((chartEtaleDiagram s ⋙ etaleBaseChange f).obj i)

/-- Vanishing on all the base changes to pointed affine étale charts implies
vanishing on the strict localization, for a sheaf pulled back from the source. -/
theorem strictFibre_cohomology_zero_of_stages (F : Sheaf X.smallEtaleTopology Ab) (q : ℕ)
    (van : ∀ i : smallPointedChart s,
      Subsingleton (Sheaf.H.{1} ((etaleAbelianInverseImage.{0,0} (W i).hom).obj F) q)) :
    Subsingleton (Sheaf.H.{1} ((etaleAbelianInverseImage.{0,0} (w)).obj F) q) := by
  let i := Classical.arbitrary (smallPointedChart s)
  let e := (etaleAbelianInverseImageCompIso'.{0,0} ((strictFibreCone s f).π.app i) (W i).hom (w)
    (Over.w ((C).π.app i)).symm).app F
  let H := Sheaf.functorH.{1,1,0,1} ((strictFibreCone s f).pt).smallEtaleTopology q
  have hi : Subsingleton (Sheaf.H.{1} ((etaleAbelianInverseImage.{0,0} ((strictFibreCone s f).π.app i)).obj
      ((etaleAbelianInverseImage.{0,0} (W i).hom).obj F)) q) := by
    apply (strictFibre_cohomology_zero_iff s f i _ q).mpr
    intro j v G iso y
    let e' := (etaleAbelianInverseImageCompIso'.{0,0} ((D).map v) (W i).hom (W j).hom
      (Over.w ((chartOverDiagram s ⋙ Over.pullback f).map v)).symm).app F
    let J := Sheaf.functorH.{1,1,0,1} ((D).obj j).smallEtaleTopology q
    have zero : Subsingleton (Sheaf.H.{1} G q) :=
      (J.mapIso (iso ≪≫ e'.symm)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr (van j)
    exact ⟨j,𝟙 j,by rw [zero.elim y 0, map_zero]⟩
  exact (H.mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr hi

local notation "L" T:arg => sheafCompose (Scheme.smallEtaleTopology T) AddCommGrpCat.uliftFunctor.{1,0}
local notation "M" A:arg => ModuleCat.{0} A

/-- Pullback of a lifted underlying module sheaf is the lift of the
underlying module pullback, for the actual Stacks inverse-image functor. -/
def strictCoefficientPullback {Y Z : Scheme.{0}} (a : Y ⟶ Z) {R : Type} [CommRing R]
    (F : Sheaf Z.smallEtaleTopology (M R)) :
    (L Y).obj (underlyingAbelian ((arithmeticPullback a (M R)).obj F)) ≅
      (etaleAbelianInverseImage.{0,0} a).obj ((L Z).obj (underlyingAbelian F)) :=
  (L Y).mapIso ((arithmeticPullbackForget a).app F).symm ≪≫
    EndpointOrthogonality.smallEtaleInverseCoefficientLift a (underlyingAbelian F) ≪≫
    (Functor.sheafPullbackConstruction.sheafPullbackIso (etaleBaseChange a) Ab
      Z.smallEtaleTopology Y.smallEtaleTopology).app _

/-- For a qcqs morphism, inverse images to the strict localization of
injective sheaves of modules on the source are acyclic for global sections. -/
theorem strictFibre_moduleInjective_acyclic {R : Type} [CommRing R] (I : Sheaf X.smallEtaleTopology (M R))
    [Injective I] (q : ℕ) :
    IsZero ((((sheafSections (C).pt.left.smallEtaleTopology (M R)).obj (op (baseObject (C).pt.left))).rightDerived (q+1)).obj
      ((arithmeticPullback (w) (M R)).obj I)) := by
  have stages (i : smallPointedChart s) :
      Subsingleton (Sheaf.H.{1} ((etaleAbelianInverseImage.{0,0} (W i).hom).obj ((L X).obj (underlyingAbelian I))) (q+1)) := by
    let E := EtaleNearbyCycles.objectSectionsLiftedCohomology (W i) I (q+1)
    have := ModuleCat.isZero_iff_subsingleton.mp
      (((sheafSections X.smallEtaleTopology (M R)).obj (op (W i))).isZero_rightDerived_obj_injective_succ q I)
    let H := Sheaf.functorH.{1,1,0,1} (W i).left.smallEtaleTopology (q+1)
    exact (E.trans (H.mapIso (strictCoefficientPullback (W i).hom I)).addCommGroupIsoToAddEquiv).symm.injective.subsingleton
  have van := strictFibre_cohomology_zero_of_stages s f _ (q+1) stages
  let G := (arithmeticPullback (w) (M R)).obj I
  let H := Sheaf.functorH.{1,1,0,1} (C).pt.left.smallEtaleTopology (q+1)
  let e := (EndpointOrthogonality.geometricModuleDerivedSections G (q+1)).addCommGroupIsoToAddEquiv.trans
    ((EtaleSiteComparison.smallEtaleClassLift (underlyingAbelian G) (q+1)).trans
      (H.mapIso (strictCoefficientPullback (w) I)).addCommGroupIsoToAddEquiv)
  exact ModuleCat.isZero_iff_subsingleton.mpr (e.toEquiv.subsingleton_congr.mpr van)

/-- A single injective resolution on the source computes ordinary module
cohomology on its base change to the strict localization of a qcqs morphism. -/
@[no_expose] def strictFibre_derivedSections {R : Type} [CommRing R]
    (F : Sheaf X.smallEtaleTopology (M R)) (q : ℕ) :
    let U := arithmeticPullback (w) (M R)
    let Γₛ := (sheafSections (C).pt.left.smallEtaleTopology (M R)).obj (op (baseObject (C).pt.left))
    ((U ⋙ Γₛ).rightDerived q).obj F ≅ (Γₛ.rightDerived q).obj (U.obj F) := by
  let U := arithmeticPullback (w) (M R)
  let Γₛ := (sheafSections (C).pt.left.smallEtaleTopology (M R)).obj (op (baseObject (C).pt.left))
  have := EtaleNearbyCycles.pullback_finiteLimits (R := R) (w)
  apply Stacks.RightDerivedComp.objIsoOfAcyclicImage U Γₛ _ _ q
  · intro n pos
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    let I := InjectiveResolution.of F
    have exactAt := (I.cocomplex_exactAt_succ m).map U
    exact (((U.mapHomologicalComplex _).obj I.cocomplex).exactAt_iff_isZero_homology (m+1)).mp exactAt |>.of_iso
      (I.isoRightDerivedObj U (m+1))
  · intro J inj n pos
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    exact strictFibre_moduleInjective_acyclic s f J m

/-- For a qcqs morphism the stalk formula in every degree follows once
sections of injective module sheaves on the strict localization lift to a
pointed neighbourhood. Injectivity in degree zero already follows from
quasi-compactness. -/
@[no_expose] def strictFibre_higherStalk_of_injectiveSectionLifts {R : Type} [CommRing R]
    (lift : ∀ (I : Sheaf X.smallEtaleTopology (M R)) [Injective I],
      Function.Surjective (EtaleField.strictDirectImageSectionMap s f I))
    (F : Sheaf X.smallEtaleTopology (M R)) (q : ℕ) :
    let Φ := (Scheme.pointSmallEtale s).sheafFiber (A := M R)
    let Γₛ := (sheafSections (C).pt.left.smallEtaleTopology (M R)).obj (op (baseObject (C).pt.left))
    Φ.obj (((push f R).rightDerived q).obj F) ≅ (Γₛ.rightDerived q).obj ((arithmeticPullback (w) (M R)).obj F) := by
  let Φ := (Scheme.pointSmallEtale s).sheafFiber (A := M R)
  have : Φ.Additive := Φ.additive_of_preserves_binary_products
  let G := push f R ⋙ Φ
  let Γₛ := (sheafSections (C).pt.left.smallEtaleTopology (M R)).obj (op (baseObject (C).pt.left))
  let H := arithmeticPullback (w) (M R) ⋙ Γₛ
  let I := InjectiveResolution.of F
  let α := ((EtaleField.strictDirectImageSectionNat (R := R) s f).mapHomologicalComplex (.up ℕ)).app I.cocomplex
  have (n : ℕ) : IsIso (α.f n) := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨EtaleField.strictDirectImageSectionMap_injective s f (I.cocomplex.X n), lift (I.cocomplex.X n)⟩
  have : IsIso α := HomologicalComplex.Hom.isIso_of_components α
  exact (exactPostcomp (push f R) Φ G (Iso.refl _) q).app F ≪≫ I.isoRightDerivedObj G q ≪≫
    (HomologicalComplex.homologyFunctor _ _ q).mapIso (asIso α) ≪≫ (I.isoRightDerivedObj H q).symm ≪≫
    strictFibre_derivedSections s f F q

end DimensionGrowth.EtaleBaseChange
