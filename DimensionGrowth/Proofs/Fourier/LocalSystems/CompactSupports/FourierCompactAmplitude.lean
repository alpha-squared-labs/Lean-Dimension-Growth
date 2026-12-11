/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierWeightedFiniteFibres
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricAffineVanishing
import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveModelCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.DenseOpenDimension
import Mathlib.CategoryTheory.Sites.Abelian

/-! The ordinary degrees above twice the dimension of a weighted phase
fibre vanish on its actual coefficient tower, before applying Fourier
t-exactness. A compactification can have components off the image. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Module MonoidalCategory
namespace DimensionGrowth
open EtaleCompactSections EllipticArtinSchreier ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients KummerSign
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- On any proper compactification, a finite coefficient level vanishes
above twice the dimension of the source of the open immersion. -/
theorem fourierCompactCohomology_above_dimension {K R : Type} [Field K] [IsSepClosed K] [NeZero (2 : K)]
    [CommRing R] {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (p : X ⟶ Spec (.of K))
    [IsProper p] (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} R)) {a e i : ℕ}
    (ann : 2^a • 𝟙 F = 0) (dim : topologicalKrullDim U ≤ e) (high : 2*e < i) :
    Subsingleton (compactCohomology j F i) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian p }
  have : TopologicalSpace.NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact j := quasiCompact_of_noetherianSpace_source j
  let π := j.imageι ≫ p
  have : CompactSpace j.image := QuasiCompact.compactSpace_of_compactSpace π
  have : IsLocallyNoetherian j.image := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsNoetherian j.image := {}
  have : QuasiSeparatedSpace j.image := IsLocallyNoetherian.quasiSeparatedSpace (X := j.image)
  have small := (topologicalKrullDim_le_of_isOpenImmersion_of_denseRange K π j.toImage j.toImage.denseRange).trans dim
  let J := extensionByZero j.toImage R
  have : J.IsLeftAdjoint := (extensionByZeroAdjunction j.toImage).isLeftAdjoint
  have : PreservesBinaryBiproducts J := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : J.Additive := Functor.additive_of_preservesBinaryBiproducts _
  have := fourierModuleCohomology_zero_of_annihilator (J.obj F) (fourierGeometricQcqsVanishing e π small a)
    (coefficientAnnihilator_map J ann) (by omega : e+e < i)
  let sq : IsPullback (𝟙 U) j.toImage j j.imageι :=
    IsPullback.of_horiz_isIso_mono ⟨(Category.id_comp j).trans j.toImage_imageι.symm⟩
  exact (sharedOpen_compactCohomology j.toImage j j.imageι sq F i).injective.subsingleton

variable {k : Type} [Field k] [Fintype k] {n : ℕ} {S : Set (Vec (Alg k) n)}
  {v u : Vec (Alg k) n → Alg k} {e i : ℕ}
local notation "Λ" => Integral k
local notation "B" => fourierComponentRing S

omit [Fintype k] in
private theorem geometric_two_ne_zero (odd : ringChar k ≠ 2) : NeZero (2 : Alg k) :=
  ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩

theorem OpenPhaseModel.compactModule_above_dimension (M : OpenPhaseModel S v)
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (dim : affineDim S ≤ e) (high : 2*e < i) :
    IsZero (M.compactModule ι ψ i) := by
  let C := fourierConstructibleCompactification (vanishingIdeal (Alg k) S) M.locus
  have := geometric_two_ne_zero odd
  have : Nontrivial (B) := (FourierConstructibleCurve.evaluation S
    ⟨_,zeroLocus_vanishingIdeal_le S M.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
  have small := M.locus.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans_le dim)
  apply (ModuleCat.extendScalars _).map_isZero
  apply (limit.isLimit _).isZero_pt
  apply (fourierOpenAdicDiagram (k := k) M.phase M.locus.ι C.j i).isZero_iff.mpr
  intro t
  apply ModuleCat.isZero_iff_subsingleton.mpr
  let F := (arithmeticPullback M.locus.ι (ModuleCat.{0} (Level k t.unop))).obj
    (levelSheaf M.phase (finiteEtale_fibre k (B) M.phase).1 t.unop)
  have ann : ((2^t.unop : ℕ) : Level k t.unop) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap (ZMod (2^t.unop)) (Level k t.unop))
      (ZMod.natCast_self (2^t.unop))
  exact fourierCompactCohomology_above_dimension C.j C.p F (coefficientAnnihilator_of_ring F ann) small high

theorem ConstructiblePhaseModel.compactModule_above_dimension (M : ConstructiblePhaseModel (k := k) S v)
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (dim : affineDim S ≤ e) (high : 2*e < i) :
    IsZero (M.compactModule odd ι ψ i) := by
  have := geometric_two_ne_zero odd
  have : Nontrivial (B) := (FourierConstructibleCurve.evaluation S
    ⟨_,zeroLocus_vanishingIdeal_le S M.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
  let := ((algebraMap (Alg k) (B)).comp (algebraMap k (Alg k))).toAlgebra
  let C := (fourierAmbientCoverModel (k := k) (K := Alg k) M.phase).base
  apply (ModuleCat.extendScalars _).map_isZero
  apply (limit.isLimit _).isZero_pt
  apply (Functor.isZero_iff _).mpr
  intro t
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact fourierCompactCohomology_above_dimension C.j C.p _
    (coefficientAnnihilator_map M.cut (fourierIntegralLevelDiagram_annihilator (k := k) M.phase t.unop))
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans_le dim) high

/-- Tensoring a fixed sign sheaf with a coefficient level preserves the
annihilator on that level, before taking the cut. -/
private theorem tensorDiagram_annihilator {X : Scheme.{0}} {R : Type} [CommRing R]
    (D : ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    (V : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (t : ℕᵒᵖ) (m : ℕ) (ann : m • 𝟙 (D.obj t) = 0) :
    m • 𝟙 (((tensorDiagram D).obj V).obj t) = 0 := by
  let J := X.smallEtaleTopology
  let N := ModuleCat.{0} R
  let T := tensorRight V.obj
  have : T.Additive := by
    constructor
    intro source target f g
    apply NatTrans.ext
    funext W
    change (f.app W + g.app W) ▷ V.obj.obj W = f.app W ▷ V.obj.obj W + g.app W ▷ V.obj.obj W
    exact MonoidalPreadditive.add_whiskerRight _ _
  exact coefficientAnnihilator_map (presheafToSheaf J N)
    (coefficientAnnihilator_map T (coefficientAnnihilator_map (sheafToPresheaf J N) ann))

theorem ConstructiblePhaseModel.signCompactModule_above_dimension (P : ConstructiblePhaseModel (k := k) S v)
    (U : ConstructiblePhaseModel (k := k) S u) (nz : ∀ x ∈ S, u x ≠ 0) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (dim : affineDim S ≤ e) (high : 2*e < i) :
    IsZero (P.signCompactModule U nz odd ι ψ i) := by
  have := geometric_two_ne_zero odd
  let := U.unitChart_nontrivial nz
  let := ((algebraMap (Alg k) U.unitChart).comp (algebraMap k (Alg k))).toAlgebra
  let C := U.unitCompactification odd
  let f := Spec.algebraMap (B) U.unitChart
  have small := f.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans_le dim)
  let r := algebraMap (B) U.unitChart P.phase
  let F := signSheaf (algebraMap (B) U.unitChart U.phase) (U.unitChartEtale odd nz) (Λ)
  apply (ModuleCat.extendScalars _).map_isZero
  apply (limit.isLimit _).isZero_pt
  apply (Functor.isZero_iff _).mpr
  intro t
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have ann := tensorDiagram_annihilator (fourierIntegralLevelDiagram (k := k) r) F t (2^t.unop)
    (fourierIntegralLevelDiagram_annihilator r t.unop)
  exact fourierCompactCohomology_above_dimension C.j C.p _ (coefficientAnnihilator_map U.unitChartCut ann) small high

/-- The actual weighted compact module of a bounded polynomial phase
vanishes above twice the geometric dimension for every character. -/
theorem geometricWeightedPolynomialCompactModule_above_dimension (P Q : Poly (Alg k) n)
    (cx : ∃ b, complexity S b) (nz : ∀ x ∈ S, eval x Q ≠ 0)
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (dim : affineDim S ≤ e) (high : 2*e < i) :
    IsZero (geometricWeightedPolynomialCompactModule S P Q cx nz odd ι ψ i) := by
  classical
  unfold geometricWeightedPolynomialCompactModule
  split
  · unfold geometricPolynomialCompactModule
    split
    · split
      · exact OpenPhaseModel.compactModule_above_dimension _ odd ι ψ dim high
      · exact ConstructiblePhaseModel.compactModule_above_dimension _ odd ι ψ dim high
    · exact isZero_zero _
  · exact ConstructiblePhaseModel.signCompactModule_above_dimension _ _ nz odd ι ψ dim high

theorem Twists.weightedCompactRank_above_dimension {p m b : ℕ} (T : Twists k p n m) (size : T.size b)
    (z : Vec (Alg k) p) (w : Vec (Alg k) m) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (dim : affineDim (T.domain z) ≤ e) (high : 2*e < i) :
    finrank Coeff (T.boundedWeightedCompactModule odd ι ψ i size z w) = 0 := by
  have : Subsingleton (T.boundedWeightedCompactModule odd ι ψ i size z w) :=
    ModuleCat.isZero_iff_subsingleton.mp (geometricWeightedPolynomialCompactModule_above_dimension
      (T.phasePolynomial z w) (T.kummerUnitPolynomial z) ⟨b,T.baseFibre_complexity size z⟩
      (T.kummerUnitPolynomial_nonzero z size) odd ι ψ dim high)
  exact finrank_zero_of_subsingleton

end DimensionGrowth
