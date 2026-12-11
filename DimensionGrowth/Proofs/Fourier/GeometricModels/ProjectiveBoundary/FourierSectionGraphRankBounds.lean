/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSectionGraphCompactRanks
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPatternSectionBetti

/-! Large-characteristic total compact Betti bound for the *derived direct image*
on parameter sections presented by a locally closed cartesian phase graph. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology MvPolynomial
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph KummerSign ArtinSchreierTwist.FiniteCoefficients ConstructiblePhaseModel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    {Y W : Scheme.{0}} {n : ℕ} {S : Set (Vec (Alg k) n)} {h f : Vec (Alg k) n → Alg k}

/-- A locally closed presentation of an actual cartesian parameter section, with its
scheme structure over the geometric field and the restrictions of both phase functions. -/
structure SignedGraphSection (r u : A) (π : Spec (.of A) ⟶ Y) (g : W ⟶ Y) (w : W ⟶ Spec (.of (Alg k)))
    (M : ConstructiblePhaseModel (k:=k) S f) (U : ConstructiblePhaseModel (k:=k) S h)
    (nz : ∀ x ∈ S,h x ≠ 0) where
  openLocus : IsOpen M.locus
  coefficients : A →+* U.unitChart
  constants : ∀ c,coefficients (algebraMap k A c)=algebraMap (Alg k) U.unitChart (algebraMap k (Alg k) c)
  phase : coefficients r = algebraMap (fourierComponentRing S) U.unitChart M.phase
  unit : coefficients u = algebraMap (fourierComponentRing S) U.unitChart U.phase
  projection : M.interiorOpen.toScheme ⟶ W
  cartesian : IsPullback (((interiorToUnitInteriorIso M U nz).hom ≫ U.unitChartInterior.ι) ≫
    Spec.map (CommRingCat.ofHom coefficients)) projection π g
  geometric : (interiorToUnitInteriorIso M U nz).hom ≫ U.unitChartInterior.ι ≫ Spec.algebraMap (Alg k) U.unitChart = projection ≫ w
  [compactSpace : CompactSpace M.interiorOpen.toScheme]
  [quasiSeparated : QuasiSeparatedSpace M.interiorOpen.toScheme]
  [separatedProjection : IsSeparated projection]
  [finiteTypeProjection : LocallyOfFiniteType projection]

/-- One budget precedes all large characteristics, all coefficient points, all affine
linear sections and their étale signed twists. It bounds the compact hypercohomology
of the restriction of `Rπ!` whenever the scheme fibre product has the given locally
closed affine phase presentation. -/
theorem signedDirectImageSection_uniformBetti (ι : Coeff →+* ℂ) (b : ℕ) : ∃ C p₀ : ℕ,
  ∀ (k : Type) [Field k] [Fintype k] (m n l : ℕ) (P : Phase k m n) (J : Fin (m+n) → Poly (Alg k) l)
    (ψ : AddChar k ℂ) (R : Type) [CommRing R] [Nontrivial R] [Algebra k R] (r u : R) (et : Algebra.Etale R (Cover u))
    (Y W : Scheme.{0}) [CompactSpace W] [QuasiSeparatedSpace W] (π : Spec (.of R) ⟶ Y) (j : CompactificationOf (Over.mk π))
    (g : W ⟶ Y) (w : W ⟶ Spec (.of (Alg k))) [IsSeparated w] [LocallyOfFiniteType w] (jw : CompactificationOf (Over.mk w)),
    p₀ < ringChar k → ringChar k≠2 → P.bounded b → l ≤ m + n → (∀ i,(J i).totalDegree≤1) → ψ≠1 →
    let T := phaseOnSection P J
    ∀ (M : ConstructiblePhaseModel (k:=k) (T.domain 0) (T.value 0)) (U : ConstructiblePhaseModel (k:=k) (T.domain 0) (T.unit 0))
      (nz : ∀ x ∈ T.domain 0,T.unit 0 x ≠ 0), (¬ ∀ x ∈ T.domain 0,T.unit 0 x = 1) →
      SignedGraphSection r u π g w M U nz →
      let Rk := signedDirectImageSectionRank ι ψ r u et π j g w jw
      (∑ i ∈ Finset.range (2*l+1),Rk (i:ℕ)) ≤ C ∧ ∀ i : ℕ, i > 2*l → Rk i = 0 := by
  obtain ⟨C,p₀,est⟩ := uniformBetti_geometricRanks referenceEtaleGraphSeed ι (3*b+1)
  refine ⟨C,p₀,fun k _ _ m n l P J ψ R _ _ _ r u et Y W _ _ π j g w _ _ jw good odd bounded dim deg nt M U nz nontriv G ↦ ?_⟩
  let T := phaseOnSection P J
  let E := referenceEtaleGraphSeed.withBettiGraphRanks ι
  have arity := bounded.1.1
  have cap : l+1+b+b*max 1 1 ≤ 3*b+1 := by simp; omega
  obtain ⟨hs,hv,hu,rest⟩ := phaseOnSection_bounded P J bounded deg
  have uniform := est k 0 l T ψ good ⟨hs.enlarge cap,hv.enlarge cap,hu.enlarge cap,rest⟩ nt 0
  let := G.compactSpace
  let := G.quasiSeparated
  let := G.separatedProjection
  let := G.finiteTypeProjection
  have each (i : ℕ) : (E.withGeometricRanks ι).rank T ψ 0 i = signedDirectImageSectionRank ι ψ r u et π j g w jw i :=
    (geometricRanks_kummer E ι T ψ 0 i M U nz odd nontriv).trans
      (signedDirectImageSectionRank_eq_signCompactModule ι ψ r u et π j g M U nz odd G.openLocus
        G.coefficients G.constants G.phase G.unit w jw G.projection G.cartesian G.geometric i).symm
  simpa only [←each] using uniform

end DimensionGrowth.Fourier
