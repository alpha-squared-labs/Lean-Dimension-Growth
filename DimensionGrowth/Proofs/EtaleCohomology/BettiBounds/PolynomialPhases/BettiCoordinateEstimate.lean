/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineCoordinateRanks

/-! The numerical estimate on a reduced affine equation model involves
only linear coordinates. It is uniform in the coefficients and independent
of the original constructible support and its phase polynomials. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Module
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom EndpointOrthogonality ConstructiblePhaseModel FourierConstructibleCurve
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients KummerSign
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k]
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "base" B:arg => ((algebraMap Ω B).comp (algebraMap k Ω)).toAlgebra

/-- Compact rank sums on reduced affine equation schemes, for one
coordinate in the additive phase and optionally one invertible coordinate
in the quadratic character. Empty equation schemes have rank zero. -/
def ReducedCoordinateBound (m r e H : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) : Prop :=
  ∀ (F : Finset (Poly Ω m)), F.card ≤ r → (∀ p ∈ F, p.totalDegree ≤ e) →
    ∀ [Nontrivial (reducedEquationRing F)],
    letI := base (reducedEquationRing F)
    ∀ (C : TauCeti.Compactification (Spec.algebraMap Ω (reducedEquationRing F)))
      (i : Fin m) (ds : Finset ℕ),
      (∑ d ∈ ds, compactTowerRank C.j (fourierIntegralLevelDiagram (k := k) (equationCoordinate F i)) ι ψ d) ≤ H ∧
      ∀ (j : Fin m), IsUnit (equationCoordinate F j) → ∀ et : Algebra.Etale _ (Cover (equationCoordinate F j)),
        (∑ d ∈ ds, compactTowerRank C.j (signedTower (k := k) (equationCoordinate F i) (equationCoordinate F j) et) ι ψ d) ≤ H

variable {n b : ℕ} (S : Set (Vec (Alg k) n)) (P Q : Poly (Alg k) n)
local notation "G" => graph S (fun x ↦ eval x P) (fun x ↦ eval x Q)
local notation "A" => fourierComponentRing S
local notation "π" => projection S P Q

/-- The two branches of the actual shared model give a presented
bound once the coordinate estimates on affine schemes are known. -/
theorem graphBound_of_coordinates {B : Type} [CommRing B] [Nontrivial B] [Algebra Ω B]
    [TopologicalSpace.NoetherianSpace (Spec (.of B))]
    (f : (A) →ₐ[Ω] B) [IsOpenImmersion (Spec.map (CommRingCat.ofHom f.toRingHom))]
    (C : TauCeti.Compactification (Spec.algebraMap Ω B)) (D : ℕᵒᵖ ⥤ ModSheaf (Spec (.of B)) (Λ))
    (cg : complexity (G) b) (cover : fourierSchemeDomain (G) cg ⊆ Set.range (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ inv (π)))
    (odd : ringChar k ≠ 2) (N E H : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (est : ReducedCoordinateBound (n+2+1) (N+1) E H ι ψ)
    (coeff : letI := base B
      let r := f (Ideal.Quotient.mk (vanishingIdeal Ω S) P)
      let u := f (Ideal.Quotient.mk (vanishingIdeal Ω S) Q)
      D = fourierIntegralLevelDiagram (k := k) r ∨
        (IsUnit u ∧ ∃ et : Algebra.Etale B (Cover u), D = signedTower (k := k) r u et)) :
    PresentedGraphBound S P Q C D (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ inv (π)) cg cover N E H ι ψ := by
  classical
  let := base B
  intro a v _ z points on count deg
  let F := patternEquations a z
  let R := reducedEquationRing F
  let g := Spec.map (CommRingCat.ofHom f.toRingHom) ≫ inv (π)
  let s := presentedStratumImmersion (G) g a v (on.trans cover) points
  let φ : B →ₐ[Ω] R := presentedCoordinateMap S P Q f a v (on.trans cover) points
  have fac : Spec.map (CommRingCat.ofHom φ.toRingHom) = s := presentedCoordinateMap_spec ..
  have base_eq : s ≫ Spec.algebraMap Ω B = Spec.algebraMap Ω R := fac ▸ scalarMap_over φ
  let ds := Finset.range (2*n+1)
  let T := D ⋙ arithmeticPullback s (ModuleCat.{0} (Λ))
  let C' := affineStratumCompactification C s base_eq
  change (∑ d ∈ ds, compactTowerRank C'.j T ι ψ d) ≤ H
  rcases subsingleton_or_nontrivial R with small | ne
  · have : IsEmpty (Spec (.of R)) := inferInstanceAs (IsEmpty (PrimeSpectrum R))
    simp only [compactTowerRank_empty,Finset.sum_const_zero,Nat.zero_le]
  · let := base R
    let i := ((0 : Fin 2).natAdd n).castSucc
    let j := ((1 : Fin 2).natAdd n).castSucc
    let r := f (Ideal.Quotient.mk (vanishingIdeal Ω S) P)
    let u := f (Ideal.Quotient.mk (vanishingIdeal Ω S) Q)
    have rp : φ r = equationCoordinate F i := presentedCoordinateMap_phase S P Q f a v (on.trans cover) points 0
    have up : φ u = equationCoordinate F j := presentedCoordinateMap_phase S P Q f a v (on.trans cover) points 1
    have bound := est F count deg C' i ds
    rcases coeff with same | ⟨unit,et,same⟩
    · let iso : T ≅ fourierIntegralLevelDiagram (k := k) (equationCoordinate F i) :=
        Functor.isoWhiskerRight (eqToIso same) _ ≪≫ additiveCoordinatesTower φ s fac r _ rp
      exact (Finset.sum_congr rfl fun d _ ↦ compactTowerRank_congr C'.j iso ι ψ d).trans_le bound.1
    · have unit' : IsUnit (equationCoordinate F j) := up ▸ unit.map φ
      have two : IsUnit (2 : R) := by
        simpa only [map_ofNat] using (Ring.two_ne_zero odd).isUnit.map (algebraMap k R)
      let et' := (cover_finiteEtale _ unit' two).1
      let iso : T ≅ signedTower (k := k) (equationCoordinate F i) (equationCoordinate F j) et' :=
        Functor.isoWhiskerRight (eqToIso same) _ ≪≫ signedCoordinatesTower φ s fac r u _ _ rp up et et'
      exact (Finset.sum_congr rfl fun d _ ↦ compactTowerRank_congr C'.j iso ι ψ d).trans_le (bound.2 j unit' et')

private theorem transportPresented {V : Scheme.{0}} [TopologicalSpace.NoetherianSpace V] {h : V ⟶ Spec (.of Ω)}
    (C : TauCeti.Compactification h) (D : ℕᵒᵖ ⥤ ModSheaf V (Λ))
    {j j' : V ⟶ Spec (.of (fourierComponentRing (G)))} [IsOpenImmersion j] [IsOpenImmersion j']
    (eq : j = j') (cg : complexity (G) b) (cov : fourierSchemeDomain (G) cg ⊆ Set.range j)
    (cov' : fourierSchemeDomain (G) cg ⊆ Set.range j') (N E H : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    PresentedGraphBound S P Q C D j cg cov N E H ι ψ → PresentedGraphBound S P Q C D j' cg cov' N E H ι ψ := by
  subst j'
  exact fun bound ↦ bound

theorem polynomialPresentedBound_of_coordinates (cx : ∃ c, complexity S c) (pt : S.Nonempty)
    (nz : ∀ x ∈ S, eval x Q ≠ 0) (odd : ringChar k ≠ 2) (cg : complexity (G) b)
    (N E H : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (est : ReducedCoordinateBound (n+2+1) (N+1) E H ι ψ) :
    PolynomialPresentedBound S P Q cx pt nz odd cg N E H ι ψ := by
  let M := polynomialConstructibleModel S P cx pt
  let U := polynomialConstructibleModel S Q cx pt
  let : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S pt.choose_spec⟩).toRingHom.domain_nontrivial
  let : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  let := base (A)
  let := U.unitChart_nontrivial nz
  let := base U.unitChart
  let l := IsScalarTower.toAlgHom Ω (A) U.unitChart
  let : IsOpenImmersion (Spec.map (CommRingCat.ofHom l.toRingHom)) := Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of (A)) U.phase
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · let id := AlgHom.id Ω (A)
    have eq : Spec.map (CommRingCat.ofHom id.toRingHom) = 𝟙 _ := Spec.map_id _
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom id.toRingHom)) := eq.symm ▸ inferInstanceAs (IsOpenImmersion (𝟙 (Spec (.of (A)))))
    have cov : fourierSchemeDomain (G) cg ⊆ Set.range (Spec.map (CommRingCat.ofHom id.toRingHom) ≫ inv (π)) := by
      rw [eq]
      exact additiveGraphOpen_contains S P Q cg
    apply transportPresented S P Q _ _ (congrArg (· ≫ inv (π)) eq) cg cov _ N E H ι ψ
    apply graphBound_of_coordinates S P Q id _ _ cg _ odd N E H ι ψ est
    exact Or.inl rfl
  · apply graphBound_of_coordinates S P Q l _ _ cg _ odd N E H ι ψ est
    exact Or.inr ⟨IsLocalization.Away.algebraMap_isUnit U.phase,U.unitChartEtale odd nz,rfl⟩

end DimensionGrowth.BettiPhaseGraph

namespace DimensionGrowth
open BettiPhaseGraph EllipticArtinSchreier

/-- A uniform bound for coordinate twists on bounded affine equation
schemes implies the full geometric BETTI obligation. -/
theorem uniformBetti_of_reducedCoordinateBounds (seed : EtaleData) (ι : Coeff →+* ℂ)
    (est : ∀ m r e, ∃ H p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] (ψ : AddChar k ℂ),
      p₀ < ringChar k → ringChar k ≠ 2 → ψ ≠ 1 → ReducedCoordinateBound m r e H ι ψ) :
    Claim.uniformBetti ((seed.withBettiGraphRanks ι).withGeometricRanks ι) := by
  apply uniformBetti_of_presentedGraphBounds
  intro n N E
  obtain ⟨H,p₀,h⟩ := est (n+2+1) (N+1) E
  exact ⟨H,p₀,fun k _ _ S P Q cx pt nz odd {_} cg ψ good nt ↦
    polynomialPresentedBound_of_coordinates S P Q cx pt nz odd cg N E H ι ψ (h k ψ good odd nt)⟩

end DimensionGrowth
