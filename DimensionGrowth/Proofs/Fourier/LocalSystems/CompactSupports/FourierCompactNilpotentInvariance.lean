/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSectionGraphCompactRanks
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericRadicialLisse
import all DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSectionGraphCompactRanks

/-! Compact cohomology of a torsion coefficient diagram commutes with
restriction across a finite universal homeomorphism, naturally in the diagram. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Opposite
namespace DimensionGrowth.Fourier
open EtaleCompactSections (arithmeticPullback)
open BettiPhaseGraph EllipticArtinSchreier KummerSign ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (R : Type) [CommRing R] {V Z : Scheme.{0}} (d : Z ⟶ V) [IsFinite d] [UniversalHomeomorphism d]
local notation "pb" m:arg => etaleModuleInverseImage.{0,0} R m
local notation "single" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)
local notation "lower" f:arg j:arg => derivedLowerShriek.{0,0} f j R

private theorem pullbackTorsionSingle {X Y : Scheme.{0}} (s : X ⟶ Y) (F : EtaleModules.{0,0} R Y)
    (h : isTorsionPlus.{0,0} R Y ((single).obj F)) :
    isTorsionPlus.{0,0} R X ((single).obj ((pb s).obj F)) := by
  let e := (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (pb s) 0).app F
  let t := isTorsionPlus_etaleModuleDerivedInverseImagePlus_obj R s _ h
  intro i
  exact IsTorsionEtaleModule.of_iso R X ((DerivedCategory.Plus.homologyFunctor _ i).mapIso e) (t i)

variable {Y : Scheme.{0}} [CompactSpace Y] [QuasiSeparatedSpace Y] (f : V ⟶ Y)
    [QuasiCompact f] [IsSeparated f] [LocallyOfFiniteType f]
    (j : CompactificationOf (Over.mk f)) (jr : CompactificationOf (Over.mk (d ≫ f)))

/-- Relative lower shriek of every coefficient module agrees with that
of its restriction to the finite universally homeomorphic cover. The
isomorphism is natural in all maps of an arbitrary torsion diagram. -/
@[no_expose] def finiteHomeomorphism_compactDiagram {I : Type} [SmallCategory I]
    (T : I ⥤ EtaleModules.{0,0} R V) (tors : ∀ a,isTorsionPlus.{0,0} R V ((single).obj (T.obj a))) :
    T ⋙ (single) ⋙ lower f j ≅ (T ⋙ pb d) ⋙ (single) ⋙ lower (d ≫ f) jr := by
  let adj := etaleModuleInverseImageAdj.{0,0} R d
  have := isEquivalence_etaleModuleDirectImage_of_universalHomeomorphism.{0,0} R d
  have := adj.isEquivalence_left_of_isEquivalence_right
  let T' := T ⋙ pb d
  let lift := (isTorsionPlus.{0,0} R Z).lift (T' ⋙ (single)) (fun a ↦ pullbackTorsionSingle R d (T.obj a) (tors a))
  let cmp := Functor.isoWhiskerLeft lift (derivedLowerShriekCompDirectImageIsoOfIsFinite R d f j jr)
  let push := etaleModuleDirectImage.{0,0} R d
  let ext := Functor.isoWhiskerLeft T' (Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso push 0)
  let unit : T ≅ T' ⋙ push := Functor.isoWhiskerLeft T (asIso adj.unit)
  exact Functor.isoWhiskerRight (Functor.isoWhiskerRight unit (single) ≪≫ ext) (lower f j) ≪≫ cmp.symm

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)

/-- Compact hypercohomology on the raw and reduced spaces gives identical
inverse-limit character ranks for all integer degrees. -/
theorem finiteHomeomorphism_compactOrderRank {Ω : Type} [Field Ω] [IsSepClosed Ω] (g : V ⟶ Spec (.of Ω))
    [QuasiCompact g] [IsSeparated g] [LocallyOfFiniteType g] (J : CompactificationOf (Over.mk g))
    (Jr : CompactificationOf (Over.mk (d ≫ g))) (T : ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) V)
    (tors : ∀ a,isTorsionPlus.{0,0} (O) V ((single).obj (T.obj a))) (i : ℤ) :
    multiplierCompactOrderRank ι ψ g J i T = multiplierCompactOrderRank ι ψ (d ≫ g) Jr i (T ⋙ etaleModuleInverseImage.{0,0} (O) d) :=
  multiplierCompactOrderRank_congr ι ψ g (d ≫ g) J Jr i i _ _
    (Functor.isoWhiskerRight (finiteHomeomorphism_compactDiagram (O) d g J Jr T tors)
      (DerivedCategory.Plus.homologyFunctor _ i))

section Section
variable {A : Type} [CommRing A] [Nontrivial A] [Algebra k A] (r u : A) (et : Algebra.Etale A (Cover u))
    {W Y₀ : Scheme.{0}} [CompactSpace W] [QuasiSeparatedSpace W] [CompactSpace V] [QuasiSeparatedSpace V]
    (π : Spec (.of A) ⟶ Y₀) (J : CompactificationOf (Over.mk π)) (s : W ⟶ Y₀)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (v : W ⟶ Spec (.of Ω)) [IsSeparated v] [LocallyOfFiniteType v]
    (jw : CompactificationOf (Over.mk v)) {q : V ⟶ W} [IsSeparated q] [LocallyOfFiniteType q]
    {t : V ⟶ Spec (.of A)} (sq : IsPullback t q π s)
local notation "T₀" => signedPrecisionDiagram ι ψ u et r
local notation "PB" m:arg => etaleModuleInverseImage.{0,0} (O) m

include sq in
/-- Use the true cartesian square on the raw scheme and then reduce its
source. This comparison uses the full dyadic tower of the original signed
direct image, for every compactification on the reduced source. -/
theorem signedSectionRank_onFiniteHomeomorphism (Cr : TauCeti.Compactification (d ≫ q ≫ v))
    (odd : ringChar k ≠ 2) (i : ℕ) :
    signedDirectImageSectionRank ι ψ r u et π J s v jw i = compactTowerRank Cr.j
      (signedTower (k:=k) r u et ⋙ arithmeticPullback (d ≫ t) (ModuleCat.{0} (Integral k))) ι ψ i := by
  have : QuasiCompact (q ≫ v) := quasiCompact_of_compactSpace _
  let Jv : CompactificationOf (Over.mk (q ≫ v)) := Nonempty.some IsCofiltered.nonempty
  let jr := EndpointOrthogonality.stacksCompactification Cr
  let first := signedSection_directImageRank v jw Jv ι ψ u et r J sq i
  let tT := (T₀) ⋙ PB t
  have tor (a : ℕᵒᵖ) := pullbackTorsionSingle (O) t ((T₀).obj a) (signedPrecisionDiagram_torsion ι ψ u et r a)
  let nil := finiteHomeomorphism_compactOrderRank d ι ψ (q ≫ v) Jv jr tT tor i
  let comp := Functor.isoWhiskerLeft (T₀) (etaleModuleInverseImageCompIso (O) d t)
  let eqn := multiplierCompactOrderRank_congr ι ψ (d ≫ q ≫ v) (d ≫ q ≫ v) jr jr i i _ _
    (Functor.isoWhiskerRight comp.symm (multiplierCompactDegree (O) _ jr i))
  exact first.trans (nil.trans (eqn.trans (pulledSignedOrderRank_eq_compactTowerRank ι ψ r u et (d ≫ t) (d ≫ q ≫ v) Cr odd i)))
end Section
end DimensionGrowth.Fourier
