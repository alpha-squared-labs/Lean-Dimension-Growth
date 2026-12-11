/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioCriticalOrderLissity
import all DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioCriticalOrderLissity
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedClosedRestriction
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioRelativeImmersionRows
import all DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioBoundaryFullCoefficients
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityCanonicalSelectorStability
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedIntegralFibreRanks

/-! Transfer of compact-row lissity from the marked ambient graph to
the native fractional phase, in the original character order. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.RatioLeray
open EndpointOrthogonality DimensionGrowth.Fourier BettiPhaseGraph EtaleCompactSections EtaleLinearHom Deligne EllipticArtinSchreier
  KummerSign ArtinSchreierTwist.FiniteCoefficients
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable {k A R : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    [CommRing R] [Nontrivial R] [Algebra k R] [IsNoetherian (Spec (.of R))] (φ : A →+* R)
    (base : ∀ a : k, φ (algebraMap k A a) = algebraMap k R a)
    (r u : A) (r' u' : R) (hr : φ r = r') (hu : φ u = u')
    (et : Algebra.Etale A (Cover u)) (et' : Algebra.Etale R (Cover u'))
    (T : OpenClosedCut (Spec (.of A))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
local notation "O" => ↥(characterOrder ι ψ)
local notation "X" => Spec (.of A)
local notation "Y" => Spec (.of R)
local notation "c" => Spec.map (CommRingCat.ofHom φ)
local notation "up" V:arg => sheafCompose (Scheme.smallEtaleTopology V) (ModuleCat.uliftFunctor.{1,0} (O))
local notation "push" => Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} (O) (c)
local notation "pb" C:arg => arithmeticPullback (c) (ModuleCat.{0} C)
local notation "signed" => signedPrecisionDiagram ι ψ u' et' r'
local notation "selected" => selectedOrderDiagram r u T ι ψ et

include base hr hu odd in
/-- At a positive precision the selected coefficient on a closed graph is
the closed direct image of the original signed coefficient at that precision. -/
def selectedClosedGraph_levelIso [IsClosedImmersion (Spec.map (CommRingCat.ofHom φ))]
    (d : ℕ) (cut : T = schemeSupportCut (Set.range (c).base) (d+1)) (n : ℕ) :
    (selected).obj (Opposite.op n) ≅ (push).obj ((signed).obj (Opposite.op (n+1))) := by
  let raw := signedTower (k:=k) r u et
  let L := orderTraceDiagram ι ψ k r ⋙ tensorCoefficientRight
    ((extendCoeff (X) (characterOrderMap ι ψ).toRingHom).obj (signSheaf u et (Integral k)))
  let F := L.obj (Opposite.op (n+1))
  have support : T.support ⊆ Set.range (c).base := by rw [cut,EndpointOrthogonality.support_eq]; exact Set.sdiff_subset
  have all : T.pull (c) = schemeSupportCut (Set.univ : Set (Y)) (d+1) := by
    rw [cut,schemeSupportCut_pull_closed (c) (c).isClosedEmbedding _ Set.Subset.rfl,
      Set.preimage_range]
  let keep := (T.selectorBaseChange (c) (O)).app F ≪≫ eqToIso (congrArg
    (fun S : OpenClosedCut (Y) ↦ (S.selector (O)).obj ((pb (O)).obj F)) all) ≪≫
    (RatioBoundaryExample.fullSelector («Y» := (Y)) (O) d).app _
  let one := Functor.isoWhiskerRight (signedPrecision_smallOrderIso ι ψ r u et odd).symm (pb (O)) ≪≫
    Functor.isoWhiskerLeft raw (extendCoeffPullbackIso (c) (characterOrderMap ι ψ).toRingHom) ≪≫
    Functor.isoWhiskerRight (signedTower_baseChange φ base r u r' u' hr hu et et')
      (extendCoeff (Y) (characterOrderMap ι ψ).toRingHom) ≪≫
    signedPrecision_smallOrderIso ι ψ r' u' et' odd
  exact (selectedClosedRestrictionIso (c) T support (O)).app F ≪≫ (push).mapIso
    ((liftedModuleInverseImage (O) (c)).app ((T.selector (O)).obj F) ≪≫
      (up (Y)).mapIso (keep ≪≫ one.app (Opposite.op (n+1))))

include base hr hu odd in
/-- Lissity of the selected relative compact images implies lissity of
the native signed row, with any compactification of the original morphism. -/
theorem signedRowLisse_of_closedGraph [IsClosedImmersion (Spec.map (CommRingCat.ofHom φ))]
    (d : ℕ) (cut : T = schemeSupportCut (Set.range (c).base) (d+1))
    {Z : Scheme.{0}} [CompactSpace Z] [QuasiSeparatedSpace Z] (g : (X) ⟶ Z) [IsSeparated g]
    [LocallyOfFiniteType g] [QuasiCompact g] (J : CompactificationOf (Over.mk g))
    (p : (Y) ⟶ Z) (fac : (c) ≫ g = p) (C : TauCeti.Compactification p) (q : ℕ)
    (loc : ∀ n : ℕ, IsFiniteTypeLocallyConstant (O) Z.smallEtaleTopology
      (PhasePair.relativeCompactCohomology (O) g J ((selected).obj (Opposite.op n)) q)) :
    signedRowLisse C ι ψ r' u' et' q := by
  subst p
  have : LocallyOfFiniteType (c) :=
    ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType (c)).mp inferInstance).2
  have : LocallyOfFiniteType ((c) ≫ g) := MorphismProperty.comp_mem _ _ _ ‹LocallyOfFiniteType (c)› ‹LocallyOfFiniteType g›
  unfold signedRowLisse
  intro n
  let F := (signed).obj (Opposite.op (n+1))
  let a := selectedClosedGraph_levelIso φ base r u r' u' hr hu et et' T ι ψ odd d cut n
  let h := lowerShriekHomology (O) g J (q:ℤ)
  let e := (lowerShriekHomologyIsoSingle (O) g J (q:ℤ)).symm.app _ ≪≫ h.mapIso a ≪≫
    (closedRelativeRowIso (O) g J (c) (q:ℤ)).app F ≪≫
    (lowerShriekHomologyIsoSingle (O) ((c) ≫ g) (J.restrictClosed (c)) (q:ℤ)).app F
  let B := Stacks.EtaleCohomology.derivedLowerShriekCompactificationIso ((c) ≫ g)
    (J.restrictClosed (c)) (stacksCompactification C) (O)
  let ch := B.app ⟨(DerivedCategory.Plus.singleFunctor _ 0).obj F,
    signedPrecisionDiagram_torsion ι ψ u' et' r' (Opposite.op (n+1))⟩
  let back := (lowerShriekHomologyIsoSingle (O) _ (stacksCompactification C) (q:ℤ)).symm.app F ≪≫
    (compactHigher_lift C (O) q).symm.app _
  exact isFiniteTypeLocallyConstant_congr _ _
    (e ≪≫ (DerivedCategory.Plus.homologyFunctor _ (q:ℤ)).mapIso ch ≪≫ back) (loc n)

end DimensionGrowth.RatioLeray
