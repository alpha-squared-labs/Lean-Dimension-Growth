/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSectionGraphRankBounds
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneResidueUnifiedSignedRank

/-! The same signed compact direct image computes the geometric Fourier rank
on every nonempty locally closed graph section, including the split unit. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology MvPolynomial
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph KummerSign ArtinSchreierTwist.FiniteCoefficients ConstructiblePhaseModel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem geometricRanks_signedModel {k : Type} [Field k] [Fintype k] {p n : ℕ}
    (seed : EtaleData) (ι : Coeff →+* ℂ) (A : Phase k p n) (ψ : AddChar k ℂ) (z : Vec (Alg k) p)
    (M : ConstructiblePhaseModel (k:=k) (A.domain z) (A.value z)) (U : ConstructiblePhaseModel (k:=k) (A.domain z) (A.unit z))
    {b : ℕ} (cx : complexity (A.domain z) b) (odd : ringChar k ≠ 2) (nz : ∀ x ∈ A.domain z, A.unit z x ≠ 0) (i : ℕ) :
    (seed.withGeometricRanks ι).rank A ψ z i = Module.finrank Coeff (M.signCompactModule U nz odd ι ψ i) := by
  by_cases one : ∀ x ∈ A.domain z, A.unit z x = 1
  · exact (Deligne.constructibleGeometricAdditiveRank A z seed ι ψ M ⟨b,cx⟩ odd one i).trans
      (Deligne.trivialUnitCompactIso M U cx odd nz one ι ψ i).toLinearEquiv.finrank_eq
  · exact geometricRanks_kummer seed ι A ψ z i M U nz odd one

/-- In odd characteristic a locally closed cartesian section computes the
shared rank even when the unit specializes to one on the entire section. -/
theorem signedGraphSection_commonRank {k R : Type} [Field k] [Fintype k] [CommRing R] [Nontrivial R] [Algebra k R]
    (seed : EtaleData) (ι : Coeff →+* ℂ) {p n : ℕ} (A : Phase k p n) (ψ : AddChar k ℂ) (z : Vec (Alg k) p)
    (r u : R) (et : Algebra.Etale R (Cover u)) {Y W : Scheme.{0}} [CompactSpace W] [QuasiSeparatedSpace W]
    (π : Spec (.of R) ⟶ Y) (j : CompactificationOf (Over.mk π)) (g : W ⟶ Y)
    (w : W ⟶ Spec (.of (Alg k))) [IsSeparated w] [LocallyOfFiniteType w] (jw : CompactificationOf (Over.mk w))
    (M : ConstructiblePhaseModel (k:=k) (A.domain z) (A.value z)) (U : ConstructiblePhaseModel (k:=k) (A.domain z) (A.unit z))
    {b : ℕ} (cx : complexity (A.domain z) b) (odd : ringChar k≠2) (nz : ∀ x ∈ A.domain z, A.unit z x ≠ 0)
    (G : SignedGraphSection r u π g w M U nz) (i : ℕ) :
    signedDirectImageSectionRank ι ψ r u et π j g w jw i = (seed.withGeometricRanks ι).rank A ψ z i := by
  let := G.compactSpace
  let := G.quasiSeparated
  let := G.separatedProjection
  let := G.finiteTypeProjection
  exact (signedDirectImageSectionRank_eq_signCompactModule ι ψ r u et π j g M U nz odd G.openLocus
      G.coefficients G.constants G.phase G.unit w jw G.projection G.cartesian G.geometric i).trans
    (geometricRanks_signedModel seed ι A ψ z M U cx odd nz i).symm

/-- One budget precedes all large characteristics, all coefficient points, all affine
linear sections and their étale signed twists. It bounds the compact hypercohomology
of the restriction of `Rπ!` whenever the scheme fibre product has the given locally
closed affine phase presentation. -/
theorem signedDirectImageSection_allUnits_uniformBetti (ι : Coeff →+* ℂ) (b : ℕ) : ∃ C p₀ : ℕ,
  ∀ (k : Type) [Field k] [Fintype k] (m n l : ℕ) (P : Phase k m n) (J : Fin (m+n) → Poly (Alg k) l)
    (ψ : AddChar k ℂ) (R : Type) [CommRing R] [Nontrivial R] [Algebra k R] (r u : R) (et : Algebra.Etale R (Cover u))
    (Y W : Scheme.{0}) [CompactSpace W] [QuasiSeparatedSpace W] (π : Spec (.of R) ⟶ Y) (j : CompactificationOf (Over.mk π))
    (g : W ⟶ Y) (w : W ⟶ Spec (.of (Alg k))) [IsSeparated w] [LocallyOfFiniteType w] (jw : CompactificationOf (Over.mk w)),
    p₀ < ringChar k → ringChar k≠2 → P.bounded b → l ≤ m + n → (∀ i,(J i).totalDegree≤1) → ψ≠1 →
    let T := phaseOnSection P J
    ∀ (M : ConstructiblePhaseModel (k:=k) (T.domain 0) (T.value 0)) (U : ConstructiblePhaseModel (k:=k) (T.domain 0) (T.unit 0))
      (nz : ∀ x ∈ T.domain 0,T.unit 0 x ≠ 0),
      SignedGraphSection r u π g w M U nz →
      let Rk := signedDirectImageSectionRank ι ψ r u et π j g w jw
      (∑ i ∈ Finset.range (2*l+1),Rk (i:ℕ)) ≤ C ∧ ∀ i : ℕ, i > 2*l → Rk i = 0 := by
  obtain ⟨C,p₀,est⟩ := uniformBetti_geometricRanks referenceEtaleGraphSeed ι (3*b+1)
  refine ⟨C,p₀,fun k _ _ m n l P J ψ R _ _ _ r u et Y W _ _ π j g w _ _ jw good odd bounded dim deg nt M U nz G ↦ ?_⟩
  let T := phaseOnSection P J
  let E := referenceEtaleGraphSeed.withBettiGraphRanks ι
  have arity := bounded.1.1
  have cap : l+1+b+b*max 1 1 ≤ 3*b+1 := by simp; omega
  obtain ⟨hs,hv,hu,rest⟩ := phaseOnSection_bounded P J bounded deg
  have uniform := est k 0 l T ψ good ⟨hs.enlarge cap,hv.enlarge cap,hu.enlarge cap,rest⟩ nt 0
  have cx := Phase.nullaryDomain_complexity (phaseOnSection_bounded P J bounded deg)
  have each (i : ℕ) := signedGraphSection_commonRank E ι T ψ 0 r u et π j g w jw M U cx odd nz G i
  simpa only [each] using uniform

end DimensionGrowth.Fourier
