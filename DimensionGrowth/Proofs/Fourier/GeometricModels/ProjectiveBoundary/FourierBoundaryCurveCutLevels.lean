/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierBoundaryCurveArbitraryModel
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleCurveStrata
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleAdicComparison
import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierAmbientCoverCharacter

/-! After a stratified constructible cut, the original regular phase has
zero compact cohomology above degree two on every integral boundary curve.
The phase, frequency and precision may all vary. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- Restricting coefficient scalars commutes with inverse image on the
small étale sites, including maps into a closed stratum. -/
def fourierPullbackRestrictCoeff {R T : Type} [CommRing R] [CommRing T] (h : R →+* T)
    {X Y : Scheme.{0}} (f : X ⟶ Y) :
    restrictCoeff Y h ⋙ arithmeticPullback f (ModuleCat.{0} R) ≅
      arithmeticPullback f (ModuleCat.{0} T) ⋙ restrictCoeff X h := by
  let U := ModuleCat.restrictScalars.{0} h
  let adj := Adjunction.ofIsLeftAdjoint U
  have : U.rightAdjoint.IsRightAdjoint := adj.isRightAdjoint
  exact Functor.isoWhiskerRight (Sheaf.composeAndSheafifyIsoSheafCompose Y.smallEtaleTopology U).symm _ ≪≫
    (etaleBaseChange f).composeAndSheafifyCompSheafPullbackIso adj ≪≫
    Functor.isoWhiskerLeft _ (Sheaf.composeAndSheafifyIsoSheafCompose X.smallEtaleTopology U)

/-- The actual integral-ring coefficient level after an affine base change. -/
def fourierIntegralLevel_pullback {k A B : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A]
    [CommRing B] [IsDomain B] [Algebra k A] [Algebra k B]
    (φ : A →+* B) (scalars : ∀ x,φ (algebraMap k A x)=algebraMap k B x) (r : A) (a : ℕ) :
    (arithmeticPullback (Spec.map (CommRingCat.ofHom φ)) (ModuleCat.{0} (Integral k))).obj
      ((fourierIntegralLevelDiagram (k:=k) r).obj ⟨a⟩) ≅
      (fourierIntegralLevelDiagram (k:=k) (φ r)).obj ⟨a⟩ :=
  (fourierPullbackRestrictCoeff (modPow k a) (Spec.map (CommRingCat.ofHom φ))).app _ ≪≫
    (restrictCoeff _ (modPow k a)).mapIso (fourierAmbientLevelPullback r φ scalars (φ r) rfl a)

theorem fourierIntegralCurve_cutPhaseHigher {k K A B : Type} [Field k] [Fintype k] [Field K]
    [IsAlgClosed K] [NeZero (2:K)] [Algebra k K] [CommRing A] [Nontrivial A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra K B] [Algebra.FiniteType K B]
    (φ : A →+* B) (scalars : ∀ x,φ (algebraMap k A x)=algebraMap k B x)
    (r : A) (dim : ringKrullDim B=1)
    {X : Scheme.{0}} (j : Spec (.of B) ⟶ X) [IsOpenImmersion j] (p : X ⟶ Spec (.of K)) [IsProper p]
    (over : j ≫ p=Spec.algebraMap K B)
    (L : Sheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{0} (Integral k)) ⥤ _)
    (strata : FourierFiniteCut L) (a d : ℕ) :
    Subsingleton (compactCohomology j
      ((arithmeticPullback (Spec.map (CommRingCat.ofHom φ)) (ModuleCat.{0} (Integral k))).obj
        (L.obj ((fourierIntegralLevelDiagram (k:=k) r).obj ⟨a⟩))) (d+3)) := by
  let R := Integral k
  let M := ModuleCat.{0} R
  let f := Spec.map (CommRingCat.ofHom φ)
  obtain ⟨s,test⟩ := strata
  obtain ⟨O,⟨x,mem⟩,on⟩ := constructibleCuts_genericOpen s f
  obtain ⟨_,⟨t,rfl⟩,atx,sub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp O.isOpen x mem
  have nt : t≠0 := fun ht ↦ atx (ht ▸ x.asIdeal.zero_mem)
  let C := Localization.Away t
  let v := Spec.algebraMap B C
  let φ' := (algebraMap B C).comp φ
  have map_eq : v ≫ f=Spec.map (CommRingCat.ofHom φ') := (Spec.map_comp _ _).symm
  have image : Set.range v=(PrimeSpectrum.basicOpen t : Set (PrimeSpectrum B)) := PrimeSpectrum.localization_away_comap_range _ _
  have : IsDomain C := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors nt)
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have : Finite {b : Spec (.of B) // b∉Set.range v} := by
    change Finite (↥((Set.range v)ᶜ : Set (Spec (.of B))))
    apply Set.Finite.to_subtype
    rw [image,PrimeSpectrum.basicOpen_eq_zeroLocus_compl,compl_compl]
    exact CurveInterpolation.finite_zeroLocus_singleton dim.le nt
  let F := (fourierIntegralLevelDiagram (k:=k) r).obj ⟨a⟩
  let H := extensionByZero (v ≫ j) R ⋙ sheafCompose X.smallEtaleTopology (forget₂ M AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0} X.smallEtaleTopology (d+3)
  let exc := (compactCohomology_cofiniteInterior v j p ((arithmeticPullback f M).obj (L.obj F)) (d+1)).trans
    (H.mapIso ((arithmeticPullbackComp M v f).symm.app _)).addCommGroupIsoToAddEquiv
  have decide (P) (hP : P∈s) : (∀ z : Spec (.of C),(v ≫ f) z∈P) ∨ (∀ z : Spec (.of C),(v ≫ f) z∉P) := by
    have memO (z : Spec (.of C)) : v z∈O := sub (by change v z∈(PrimeSpectrum.basicOpen t : Set (PrimeSpectrum B));rw [←image];exact ⟨z,rfl⟩)
    rcases on P hP with yes|no
    · exact .inl fun z ↦ yes _ (memO z)
    · exact .inr fun z ↦ no _ (memO z)
  rcases test (v ≫ f) decide with yes|no
  · have lin (z : k) : φ' (algebraMap k A z)=algebraMap k C z := by
      change algebraMap B C (φ (algebraMap k A z))=_
      rw [scalars,←IsScalarTower.algebraMap_apply k B C]
    let cmp := (yes F).some ≪≫ eqToIso (congrArg (fun m ↦ (arithmeticPullback m M).obj F) map_eq) ≪≫
      fourierIntegralLevel_pullback φ' lin r a
    let e := (exc.trans (H.mapIso cmp).addCommGroupIsoToAddEquiv).trans
      (fourierIntegralRegularLevelCompact (φ' r) (v ≫ j) a (d+3))
    have fac : (v ≫ j) ≫ p=Spec.algebraMap K C := by
      rw [Category.assoc,over]
      change Spec.map _ ≫ Spec.map _=_
      rw [←Spec.map_comp]
      apply congrArg Spec.map
      ext z
      exact (IsScalarTower.algebraMap_apply K B C z).symm
    have van := fourierAffinePhaseCurve_anyModelHigher (k:=k) (φ' r)
      (CurveInterpolation.curve_away_dimension_one (K:=K) dim t nt) (v ≫ j) p fac a d
    exact ⟨fun x y ↦ e.injective (van.elim _ _)⟩
  · have : (extensionByZero (v ≫ j) R).IsLeftAdjoint := (extensionByZeroAdjunction _).isLeftAdjoint
    have z := H.map_isZero (no F)
    exact ⟨fun x y ↦ exc.injective ((AddCommGrpCat.isZero_iff_subsingleton.mp z).elim _ _)⟩

end DimensionGrowth
