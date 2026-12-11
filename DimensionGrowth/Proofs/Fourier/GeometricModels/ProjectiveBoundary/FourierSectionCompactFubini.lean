/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedIntegralFibreRanks
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompactSupportLeray
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.InverseImageTorsion

/-! Compact hypercohomology of a parameter section of the actual derived
Fourier direct image, compared with a single compact computation on the total space. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier KummerSign ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (R : Type) [CommRing R] {X Y V W : Scheme.{0}}
    {π : X ⟶ Y} (j : CompactificationOf (Over.mk π)) {g : W ⟶ Y} {t : V ⟶ X} {q : V ⟶ W}
    (sq : IsPullback t q π g) {Ω : Type} [Field Ω] (v : W ⟶ Spec (.of Ω))
    [CompactSpace V] [QuasiSeparatedSpace V] [CompactSpace W] [QuasiSeparatedSpace W]
    [IsSeparated q] [LocallyOfFiniteType q] [IsSeparated v] [LocallyOfFiniteType v]
    (jw : CompactificationOf (Over.mk v)) (jv : CompactificationOf (Over.mk (q ≫ v)))
local notation "D" M:arg => DerivedCategory.Plus (EtaleModules.{0,0} R M)
local notation "pb" h:arg => etaleModuleDerivedInverseImagePlus.{0,0} R h
local notation "shr" π:arg j:arg => derivedLowerShriek.{0,0} π j R
local notation "compact" v:arg j:arg => compactlySupportedCohomology.{0,0} Ω v j R
local notation "single" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)

/-- Proper base change after compactification and compact Leray identify the
*derived complexes* functorially in all coefficient maps, for every section. -/
@[no_expose] def sectionCompactFubini {I : Type} [SmallCategory I] (T : I ⥤ (D X))
    (tors : ∀ d,isTorsionPlus.{0,0} R X (T.obj d)) :
    ((T ⋙ (shr π j)) ⋙ (pb g)) ⋙ (compact v jw) ≅ (T ⋙ (pb t)) ⋙ (compact (q ≫ v) jv) := by
  have : QuasiCompact v := quasiCompact_of_compactSpace _
  have : QuasiCompact (q ≫ v) := quasiCompact_of_compactSpace _
  let A := (isTorsionPlus.{0,0} R X).lift T tors
  let B := (isTorsionPlus.{0,0} R V).lift (T ⋙ (pb t)) (fun a ↦ isTorsionPlus_etaleModuleDerivedInverseImagePlus_obj R t _ (tors a))
  let e := Functor.isoWhiskerLeft A (derivedLowerShriekBaseChangeIso R sq j)
  let h := Functor.isoWhiskerLeft B (compactlySupportedCohomologyLerayIso Ω q v (j.baseChange sq) jw jv R)
  exact Functor.isoWhiskerRight e (compact v jw) ≪≫ h.symm

/-- For a sheaf diagram, inverse image on the total section is the ordinary
sheaf pullback. Compact hypercohomology in degree `i` keeps every diagram arrow. -/
@[no_expose] def sectionCompactGroupsFubini {I : Type} [SmallCategory I] (T : I ⥤ EtaleModules.{0,0} R X)
    (tors : ∀ d,isTorsionPlus.{0,0} R X ((single).obj (T.obj d))) (i : ℤ) :
    ((T ⋙ (single) ⋙ (shr π j)) ⋙ (pb g)) ⋙ compactlySupportedCohomologyGroup.{0,0} Ω v jw R i ≅
      (T ⋙ etaleModuleInverseImage.{0,0} R t) ⋙ (single) ⋙ compactlySupportedCohomologyGroup.{0,0} Ω (q ≫ v) jv R i := by
  let e := sectionCompactFubini R j sq v jw jv (T ⋙ (single)) tors
  let s := Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (etaleModuleInverseImage.{0,0} R t) 0
  exact Functor.isoWhiskerRight e (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} R) i) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft T s) (compactlySupportedCohomologyGroup.{0,0} Ω (q ≫ v) jv R i)

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (u : A) (et : Algebra.Etale A (Cover u)) (r : A)
local notation "O" => ↥(characterOrder ι ψ)
local notation "X₀" => Spec (.of A)
local notation "T₀" => signedPrecisionDiagram ι ψ u et r
local notation "rat" => ModuleCat.extendScalars.{0,0,1} (orderToCharacterField ι ψ)

/-- On an actual signed Fourier phase the inverse-limit rank of compact
hypercohomology of the section of `Rπ!` is the project compact order rank
on the cartesian section of the total space. -/
theorem signedSection_directImageRank {π₀ : (X₀) ⟶ Y} (j₀ : CompactificationOf (Over.mk π₀))
    {t₀ : V ⟶ (X₀)} (sq₀ : IsPullback t₀ q π₀ g) (i : ℤ) :
    Module.finrank ↥(characterCoefficientField ι ψ) ((rat).obj (limit
      ((((T₀) ⋙ (single) ⋙ derivedLowerShriek.{0,0} π₀ j₀ (O)) ⋙ etaleModuleDerivedInverseImagePlus.{0,0} (O) g) ⋙
        compactlySupportedCohomologyGroup.{0,0} Ω v jw (O) i))) =
      multiplierCompactOrderRank ι ψ (q ≫ v) jv i ((T₀) ⋙ etaleModuleInverseImage.{0,0} (O) t₀) := by
  let e := sectionCompactGroupsFubini (O) j₀ sq₀ v jw jv (T₀) (signedPrecisionDiagram_torsion ι ψ u et r) i
  exact (multiplierCompactOrderRank_of_limitIso ι ψ (q ≫ v) jv i _ (HasLimit.isoOfNatIso e)).symm

end DimensionGrowth.Fourier
