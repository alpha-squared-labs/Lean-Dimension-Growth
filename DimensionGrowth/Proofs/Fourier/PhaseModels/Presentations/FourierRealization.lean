/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierBoundedConstructible
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierBoundaryComparison
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityDeckComparison
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierDeckCohomology
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityFiniteDeckStalk
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityDirectImage
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityOverlapDeck
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseBoundaryLift
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityDeckStalk
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierTransformTower
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorPoint
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorSupportInversion
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierKernelRanks
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierLineConservative
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizedSupport
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactAmplitude
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierOpenCoefficientTower
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleConstructibleStalkRank
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierLisseStratification
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineConstituents
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierMiddlePolynomialRank
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedCharacterEuler
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierProjectiveUnramified
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricRankInputs

/-! Comparison of the normalized Fourier–Deligne transform with the
operations on the shared étale realization. Its perverse t-structure
controls the ordinary stalks and the simple objects simultaneously. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Module
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier
universe v u

/-- Uniform characteristic cutoff for the ordinary Artin–Schreier tower
on bounded curves. -/
def unitCurveCutoff (b : ℕ) : ℕ := (fourier_uniformOriginalCurveAdic b).choose

/-- The actual compact rank in every degree when the quadratic unit restricts
to one on the given geometric fibre. -/
theorem curveRank_of_unit_onFibre (base : EtaleData) (ι : Coeff →+* ℂ) {k : Type} [Field k] [Fintype k]
    {p n m b : ℕ} (T : Twists k p n m) (size : T.size b) (ψ : AddChar k ℂ)
    (z : Vec (Alg k) p) (w : Vec (Alg k) m) (dim : affineDim (T.domain z) = 1)
    (unit : ∀ x ∈ T.domain z, MvPolynomial.eval x (T.kummerUnitPolynomial z) = 1) (i : ℕ) :
    (base.withGeometricRanks ι).rank T.family ψ (Fin.append z w) i =
      finrank Coeff (T.curveAdicCohomology size z w dim ι ψ i) := by
  have small : affineDim (T.family.domain (Fin.append z w)) ≤ 1 := by
    change affineDim (T.domain (front (Fin.append z w))) ≤ 1
    rw [show front (Fin.append z w) = z from funext (Fin.append_left z w)]
    exact dim.le
  rw [geometricRanks_low base ι _ ψ _ i small,
    geometricOpenRanks_fibre base ι k (p+m) n T.family ψ (Fin.append z w) i, T.family_geometricFibre_eq_frozen z w]
  apply geometricOpenRanks_eq base ι (T.frozenPolynomialPhase z w) ψ 0 i _ (T.curveOpenPhaseModel size z w dim)
  intro x hx
  exact (T.kummerUnitPolynomial_eval z x).symm.trans (unit x hx)

/-- The ordinary support clause in every degree for unweighted curves in
large characteristic. Finite output fibres give the exceptional set
codimension at least one in degree two. All higher degrees vanish. -/
theorem unitCurveSupport_onFibre (base : EtaleData) (ι : Coeff →+* ℂ) {k : Type} [Field k] [Fintype k]
    {p n m b : ℕ} (T : Twists k p n m) (size : T.size b) (finite : T.finiteFibres)
    (odd : ringChar k ≠ 2) (large : unitCurveCutoff b < ringChar k) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
    (z : Vec (Alg k) p) (dim : affineDim (T.domain z) = 1)
    (unit : ∀ x ∈ T.domain z, MvPolynomial.eval x (T.kummerUnitPolynomial z) = 1) (i : ℕ) :
    codimAtLeast {w | (base.withGeometricRanks ι).rank T.family ψ (Fin.append z w) i ≠ 0} (i-1) := by
  by_cases low : i ≤ 1
  · rw [Nat.sub_eq_zero_of_le low]
    exact Or.inr ⟨Nat.zero_le _,by simpa using (affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ _)⟩
  by_cases high : 2 < i
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ hw
      ((T.geometricRanks_weighted odd ι ψ i size z w base).trans
        (T.weightedCompactRank_above_dimension (e := 1) size z w odd ι ψ (by simpa using dim.le) high)))
  obtain rfl : i = 2 := by omega
  let W := {w | (base.withGeometricRanks ι).rank T.family ψ (Fin.append z w) 2 ≠ 0}
  have incl : W ⊆ T.levelExceptions 1 z := by
    intro w hw
    by_contra out
    have van := (fourier_uniformOriginalCurveAdic b).choose_spec k large p n m T size z w dim out ι ψ nt 0
    have := ModuleCat.isZero_iff_subsingleton.mp van
    exact hw ((curveRank_of_unit_onFibre base ι T size ψ z w dim unit 2).trans finrank_zero_of_subsingleton)
  rcases T.levelExceptions_codimension size finite z (e := 1) (by simpa using dim) zero_lt_one with empty | ⟨le, bound⟩
  · exact Or.inl (Set.subset_empty_iff.mp (empty ▸ incl))
  · exact Or.inr ⟨le,(affineDim_mono incl).trans bound⟩

/-- The fibrewise result specializes to a globally trivial Kummer unit. -/
theorem unitCurveSupport (base : EtaleData) (ι : Coeff →+* ℂ) {k : Type} [Field k] [Fintype k]
    {p n m b : ℕ} (T : Twists k p n m) (size : T.size b) (finite : T.finiteFibres) (unit : T.unit = 1)
    (odd : ringChar k ≠ 2) (large : unitCurveCutoff b < ringChar k) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
    (z : Vec (Alg k) p) (dim : affineDim (T.domain z) = 1) (i : ℕ) :
    codimAtLeast {w | (base.withGeometricRanks ι).rank T.family ψ (Fin.append z w) i ≠ 0} (i-1) :=
  unitCurveSupport_onFibre base ι T size finite odd large ψ nt z dim
    (fun x _ ↦ by simp [T.kummerUnitPolynomial_eval, unit, geometric]) i

/-- A t-exact normalized equivalence realizing the two perverse predicates
and the Fourier operation on these same objects. -/
structure NormalizedHeartComparison (E : EtaleData) (k : Type) [Field k] [Fintype k]
    (m : ℕ) (ψ : AddChar k ℂ) where
  D : Type u
  [category : Category.{v} D]
  [preadditive : Preadditive D]
  [zero : HasZeroObject D]
  [shift : HasShift D ℤ]
  [additiveShift : ∀ j : ℤ, (shiftFunctor D j).Additive]
  [triangulated : Pretriangulated D]
  t : TStructure D
  transform : D ≌ D
  [commShift : transform.functor.CommShift ℤ]
  [triangulatedFunctor : transform.functor.IsTriangulated]
  [exactFunctor : transform.functor.TExact t t]
  realize : E.complex k m → D
  heart : ∀ L, E.perverse L ↔ t.heart (realize L)
  simple : ∀ L, E.simplePerverse L ↔ SimpleInHeart t (realize L)
  comparison : ∀ L, realize (E.fourier ψ L) ≅ transform.functor.obj (realize L)

attribute [local instance] NormalizedHeartComparison.category NormalizedHeartComparison.preadditive
  NormalizedHeartComparison.zero NormalizedHeartComparison.shift NormalizedHeartComparison.additiveShift
  NormalizedHeartComparison.triangulated NormalizedHeartComparison.commShift
  NormalizedHeartComparison.triangulatedFunctor NormalizedHeartComparison.exactFunctor

/-- The two stalk comparisons and the heart comparison on the same
normalized equivalence. The signed ordinary stalk degree of the
transformed complex is i−m−e. -/
structure NormalizedComparison (E : EtaleData) (ι : Coeff →+* ℂ) (k : Type) [Field k] [Fintype k]
    (m : ℕ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) extends NormalizedHeartComparison.{v,u} E k m ψ where
  support : D → ℤ → Set (Vec (Alg k) m)
  upper : ∀ X, t.IsLE X 0 ↔ ∀ j, dimAtMost (support X j) (-j)
  fibre : ∀ {p n b : ℕ} (T : Twists k p n m) (size : T.size b), T.finiteFibres →
    ∀ z (e : ℕ), affineDim (T.domain z) = ↑e → 0 < e →
      ¬(e = 1 ∧ (∀ x ∈ T.domain z, MvPolynomial.eval x (T.kummerUnitPolynomial z) = 1) ∧ unitCurveCutoff b < ringChar k) → ∃ X : D,
      (∀ j, support X j = T.shiftedOutputSupport size z e odd ι ψ j) ∧
      ∀ i > e, i ≤ 2*e → {w | finrank Coeff (T.boundedWeightedCompactModule odd ι ψ i size z w) ≠ 0} ⊆
        support (transform.functor.obj X) ((i : ℤ)-m-e)

/-- The `Claim.fourierSupport` and `Claim.scalarDilation` input with all four conjuncts. Its three geometric
inputs concern the same base: generic quantitative lissity, comparison
with the normalized equivalence, and Euler–Poincaré on the curve systems. -/
theorem perverseFourierInput_of_comparisons (base : EtaleData) (ι : Coeff →+* ℂ)
    (dense : GenericLissePieces (base.withGeometricRanks ι))
    (normalized : ∀ (k : Type) [Field k] [Fintype k] (m : ℕ) (ψ : AddChar k ℂ)
      (odd : ringChar k ≠ 2), ψ ≠ 1 → Nonempty (NormalizedComparison.{v,u} (base.withGeometricRanks ι) ι k m ψ odd))
    (curve : ∀ (k : Type) [Field k] [Fintype k] (P : Finset (Point (Alg k) 2))
      (L : (base.withGeometricRanks ι).curveSystem k P), ringChar k ≠ 2 → CurveFormula (base.withGeometricRanks ι) L) :
    Claim.perverseFourierInput (base.withGeometricRanks ι) := by
  let E := base.withGeometricRanks ι
  refine ⟨uniformStrata_of_generic E dense, geometricRanks_ordinaryFourierSupport base ι ?_, ?_, curve⟩
  · intro k _ _ p n m T ψ odd b size finite nt z e i dim pos high
    by_cases band : i ≤ 2*e
    · by_cases curve : e = 1 ∧ (∀ x ∈ T.domain z, MvPolynomial.eval x (T.kummerUnitPolynomial z) = 1) ∧ unitCurveCutoff b < ringChar k
      · obtain ⟨rfl,unit,large⟩ := curve
        simpa only [T.geometricRanks_weighted odd ι ψ i size z _ base] using
          unitCurveSupport_onFibre base ι T size finite odd large ψ nt z (by simpa using dim) unit i
      obtain ⟨N⟩ := normalized k m ψ odd nt
      obtain ⟨X, source, stalk⟩ := N.fibre T size finite z e dim pos curve
      exact ordinarySupport_of_normalizedTransform T N.t N.transform.functor N.support N.upper
        ι ψ odd size finite z dim high.le X source (stalk i high band)
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦
        hw (T.weightedCompactRank_above_dimension size z w odd ι ψ dim.le (lt_of_not_ge band)))
  · intro k _ _ m ψ L odd nt
    obtain ⟨N⟩ := normalized k m ψ odd nt
    exact preservesPerverse E ψ N.t N.transform N.realize N.heart N.simple N.comparison L

/-- The curve comparison can use a finite-coefficient GOS identity on
the reduction of the same lattice and compact complex. -/
theorem perverseFourierInput_of_geometricModels (base : EtaleData) (ι : Coeff →+* ℂ)
    (dense : GenericLisseModels (base.withGeometricRanks ι))
    (normalized : ∀ (k : Type) [Field k] [Fintype k] (m : ℕ) (ψ : AddChar k ℂ)
      (odd : ringChar k ≠ 2), ψ ≠ 1 → Nonempty (NormalizedComparison.{v,u} (base.withGeometricRanks ι) ι k m ψ odd))
    (curves : IntegralCurveModels (base.withGeometricRanks ι)) :
    Claim.perverseFourierInput (base.withGeometricRanks ι) :=
  perverseFourierInput_of_comparisons base ι (genericLissePieces_of_models _ dense) normalized
    (fun _ _ _ _ L odd ↦ curveFormula_of_integralModels curves L odd)

/-- The same normalized transform together with a geometric residual
fibre for every curve system. Two-primary monodromy is handled on the
original curve by the constant filtration. -/
theorem perverseFourierInput_of_monodromyModels (base : EtaleData) (ι : Coeff →+* ℂ)
    (dense : GenericLisseModels (base.withGeometricRanks ι))
    (normalized : ∀ (k : Type) [Field k] [Fintype k] (m : ℕ) (ψ : AddChar k ℂ)
      (odd : ringChar k ≠ 2), ψ ≠ 1 → Nonempty (NormalizedComparison.{v,u} (base.withGeometricRanks ι) ι k m ψ odd))
    (curves : IntegralCurveMonodromyModels (base.withGeometricRanks ι)) :
    Claim.perverseFourierInput (base.withGeometricRanks ι) :=
  perverseFourierInput_of_comparisons base ι (genericLissePieces_of_models _ dense) normalized
    (fun _ _ _ _ L odd ↦ curveFormula_of_monodromyModels curves L odd)

/-- The residual local systems in the curve clause are constructed from
the continuous unramified generic action of the given integral models. -/
theorem perverseFourierInput_of_descentModels (base : EtaleData) (ι : Coeff →+* ℂ)
    (dense : GenericLisseModels (base.withGeometricRanks ι))
    (normalized : ∀ (k : Type) [Field k] [Fintype k] (m : ℕ) (ψ : AddChar k ℂ)
      (odd : ringChar k ≠ 2), ψ ≠ 1 → Nonempty (NormalizedComparison.{v,u} (base.withGeometricRanks ι) ι k m ψ odd))
    (curves : IntegralCurveDescentModels (base.withGeometricRanks ι)) :
    Claim.perverseFourierInput (base.withGeometricRanks ι) :=
  perverseFourierInput_of_monodromyModels base ι dense normalized (monodromyModels_of_descentModels curves)

end DimensionGrowth.Fourier
