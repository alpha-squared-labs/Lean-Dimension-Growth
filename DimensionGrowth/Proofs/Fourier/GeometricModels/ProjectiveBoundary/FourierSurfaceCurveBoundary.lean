/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierBoundaryCurveCutLevels
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierBoundaryCurveLocalization
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagramComparison

/-! Excision of the entire one-dimensional boundary for the original
binary levels of a stratified constructible phase on a surface. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {k K A B : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K] [NeZero (2:K)]
  [Algebra k K] [CommRing A] [Nontrivial A] [Algebra k A] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
local notation "M" => ModuleCat.{0} (Integral k)
local notation "Sh" => Sheaf (Spec (.of A)).smallEtaleTopology M

/-- The scheme boundary may be reducible, singular or zero-dimensional.
At each precision the restricted original phase sheaf, with its single
fixed constructible cut, has zero compact groups above degree two. -/
theorem fourierReducedCurve_cutPhaseHigher (I : Ideal B) (rad : I.IsRadical)
    (dim : ringKrullDim (B ⧸ I)≤1) [Algebra k (B ⧸ I)] (φ : A →+* B ⧸ I)
    (scalars : ∀ x,φ (algebraMap k A x)=algebraMap k (B ⧸ I) x) (r : A)
    {X : Scheme.{0}} (j : Spec (.of (B ⧸ I)) ⟶ X) [IsOpenImmersion j] (p : X ⟶ Spec (.of K))
    [IsProper p] (over : j ≫ p=Spec.algebraMap K (B ⧸ I)) (L : Sh ⥤ Sh) (cut : FourierFiniteCut L) (a d : ℕ) :
    Subsingleton (compactCohomology j ((arithmeticPullback (Spec.map (CommRingCat.ofHom φ)) M).obj
      (L.obj ((fourierIntegralLevelDiagram (k:=k) r).obj ⟨a⟩))) (d+3)) := by
  apply fourierAffineCurve_branchReduction I rad dim j p _ (d+1)
  intro t dom dt
  let C := Localization.Away t
  let v := Spec.algebraMap (B ⧸ I) C
  let φ' := (algebraMap (B ⧸ I) C).comp φ
  let f := Spec.map (CommRingCat.ofHom φ)
  have eq' : v ≫ f=Spec.map (CommRingCat.ofHom φ') := (Spec.map_comp _ _).symm
  have lin (z : k) : φ' (algebraMap k A z)=algebraMap k C z := by
    change algebraMap (B ⧸ I) C (φ (algebraMap k A z))=_
    rw [scalars,←IsScalarTower.algebraMap_apply k (B ⧸ I) C]
  have fac : (v ≫ j) ≫ p=Spec.algebraMap K C := by
    rw [Category.assoc,over]
    change Spec.map _ ≫ Spec.map _=_
    rw [←Spec.map_comp]
    apply congrArg Spec.map
    ext z
    exact (IsScalarTower.algebraMap_apply K (B ⧸ I) C z).symm
  let F := L.obj ((fourierIntegralLevelDiagram (k:=k) r).obj ⟨a⟩)
  let H := extensionByZero (v ≫ j) (Integral k) ⋙ sheafCompose X.smallEtaleTopology (forget₂ M AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0} X.smallEtaleTopology (d+3)
  let e := (H.mapIso ((arithmeticPullbackComp M v f).symm.app F ≪≫
    eqToIso (congrArg (fun m ↦ (arithmeticPullback m M).obj F) eq'))).addCommGroupIsoToAddEquiv
  have van := fourierIntegralCurve_cutPhaseHigher φ' lin r dt (v ≫ j) p fac L cut a d
  exact ⟨fun x y ↦ e.injective (van.elim _ _)⟩

/-- The localization morphism itself is linear over the original
coefficient ring. Vanishing on the interior boundary makes it invertible. -/
def fourierCompactModule_exciseOfCompact {R : Type} [CommRing R] {U V Z X : Scheme.{0}}
    (u : U ⟶ V) [IsOpenImmersion u] (j : V ⟶ X) [IsOpenImmersion j]
    (i : Z ⟶ V) [IsClosedImmersion i] [QuasiCompact (i ≫ j)] (outside : Set.range i=(Set.range u)ᶜ)
    (F : Sheaf V.smallEtaleTopology (ModuleCat.{0} R)) (q : ℕ)
    (van : ∀ t ∈ ({q,q+1} : Set ℕ), Subsingleton (compactCohomology (i ≫ j).toImage
      ((arithmeticPullback i (ModuleCat.{0} R)).obj F) t)) :
    (fourierCompactModuleFunctor j R (q+1)).obj F ≅
      (fourierCompactModuleFunctor (u ≫ j) R (q+1)).obj ((arithmeticPullback u (ModuleCat.{0} R)).obj F) := by
  let L := openLocalization (u ≫ j) ((extensionByZero j R).obj F)
  let v := (fourierModuleCohomologyFunctor X R (q+1)).map L.f
  have bij : Function.Bijective v := interiorBoundary_localizationBijective_ofCompact u j i outside F q van
  exact (LinearEquiv.ofBijective v.hom bij).toModuleIso.symm ≪≫
    (fourierCompactModuleFunctor (u ≫ j) R (q+1)).mapIso (sharedOpen_restrictExtension u j F)

/-- Removing a one-dimensional boundary on an affine surface
preserves the actual finite-level compact group in degree four
and above, on the same proper model and for every polynomial phase. -/
def fourierSurface_cutModuleExcision (I : Ideal B) (rad : I.IsRadical) (dim : ringKrullDim (B ⧸ I)≤1)
    [Algebra k (B ⧸ I)] [Algebra K A] (φ : A →+* B ⧸ I)
    (scalarK : ∀ x,φ (algebraMap K A x)=algebraMap K (B ⧸ I) x)
    (scalark : ∀ x,φ (algebraMap k A x)=algebraMap k (B ⧸ I) x)
    [IsClosedImmersion (Spec.map (CommRingCat.ofHom φ))]
    {U X : Scheme.{0}} (u : U ⟶ Spec (.of A)) [IsOpenImmersion u]
    (outside : Set.range (Spec.map (CommRingCat.ofHom φ))=(Set.range u)ᶜ)
    (j : Spec (.of A) ⟶ X) [IsOpenImmersion j] (p : X ⟶ Spec (.of K)) [IsProper p]
    (over : j ≫ p=Spec.algebraMap K A) (r : A) (L : Sh ⥤ Sh) (cut : FourierFiniteCut L) (a d : ℕ) :
    let F := L.obj ((fourierIntegralLevelDiagram (k:=k) r).obj ⟨a⟩)
    (fourierCompactModuleFunctor j (Integral k) (d+4)).obj F ≅
      (fourierCompactModuleFunctor (u ≫ j) (Integral k) (d+4)).obj ((arithmeticPullback u M).obj F) := by
  intro F
  let i := Spec.map (CommRingCat.ofHom φ)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := {}
  have : QuasiCompact (i ≫ j) := inferInstance
  let h := i ≫ j
  have fac : h.toImage ≫ h.imageι ≫ p=Spec.algebraMap K (B ⧸ I) := by
    rw [←Category.assoc,h.toImage_imageι]
    change (i ≫ j) ≫ p=_
    rw [Category.assoc,over]
    change Spec.map _ ≫ Spec.map _=_
    rw [←Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact scalarK x
  have both (b : ℕ) := fourierReducedCurve_cutPhaseHigher I rad dim φ scalark r h.toImage (h.imageι ≫ p) fac L cut a b
  apply fourierCompactModule_exciseOfCompact u j i outside F (d+3)
  intro t mem
  rcases mem with rfl|eq
  · exact both d
  · obtain rfl : t=d+3+1 := eq
    exact both (d+1)

/-- The underlying additive comparison in each degree. -/
def fourierSurface_cutLevelExcision (I : Ideal B) (rad : I.IsRadical) (dim : ringKrullDim (B ⧸ I)≤1)
    [Algebra k (B ⧸ I)] [Algebra K A] (φ : A →+* B ⧸ I)
    (scalarK : ∀ x,φ (algebraMap K A x)=algebraMap K (B ⧸ I) x)
    (scalark : ∀ x,φ (algebraMap k A x)=algebraMap k (B ⧸ I) x)
    [IsClosedImmersion (Spec.map (CommRingCat.ofHom φ))]
    {U X : Scheme.{0}} (u : U ⟶ Spec (.of A)) [IsOpenImmersion u]
    (outside : Set.range (Spec.map (CommRingCat.ofHom φ))=(Set.range u)ᶜ)
    (j : Spec (.of A) ⟶ X) [IsOpenImmersion j] (p : X ⟶ Spec (.of K)) [IsProper p]
    (over : j ≫ p=Spec.algebraMap K A) (r : A) (L : Sh ⥤ Sh) (cut : FourierFiniteCut L) (a d : ℕ) :
    let F := L.obj ((fourierIntegralLevelDiagram (k:=k) r).obj ⟨a⟩)
    compactCohomology j F (d+4) ≃+ compactCohomology (u ≫ j) ((arithmeticPullback u M).obj F) (d+4) :=
  (fourierSurface_cutModuleExcision I rad dim φ scalarK scalark u outside j p over r L cut a d).toLinearEquiv.toAddEquiv

end DimensionGrowth
