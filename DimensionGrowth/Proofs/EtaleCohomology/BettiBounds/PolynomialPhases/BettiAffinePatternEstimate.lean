/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphStratumSum
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPolynomialSource

/-! The remaining numerical input to the shared BETTI assertion can
be tested on individual uncut locally closed affine graph patterns. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom EndpointOrthogonality ConstructiblePhaseModel FourierConstructibleCurve
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients KummerSign
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {n b : ℕ} (S : Set (Vec (Alg k) n)) (P Q : Poly (Alg k) n)
local notation "G" => graph S (fun x ↦ eval x P) (fun x ↦ eval x Q)
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "A" => fourierComponentRing S
local notation "π" => projection S P Q
local notation "base" B:arg => ((algebraMap Ω B).comp (algebraMap k Ω)).toAlgebra

/-- A per-pattern numerical bound only on graph cells contained in the
support, with bounded presentations in one additional inverse coordinate. -/
def UncutPatternBound (cg : complexity (G) b) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    {f : X ⟶ Spec (.of Ω)} (C : TauCeti.Compactification f) (D : ℕᵒᵖ ⥤ ModSheaf X (Λ))
    (j : X ⟶ Spec (.of (fourierComponentRing (G)))) (N E B : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) : Prop :=
  ∀ (a : Finset (Poly Ω (n+2))) (v : Fin a.card → Bool), a.card ≤ N →
    let z := polynomialVanishingProfile a v
    {y | zeroPattern a y = z} ⊆ (G) →
    {p | primePattern (G) a p = z} ⊆ fourierSchemeDomain (G) cg →
    (patternEquations a z).card ≤ N+1 → (∀ h ∈ patternEquations a z, h.totalDegree ≤ E) →
    ∑ d ∈ Finset.range (2*n+1), uncutStratumRank (polynomialTestOpens (G) j a) C D v d ι ψ ≤ B

theorem graphSum_of_uncutBound (cg : complexity (G) b) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    {f : X ⟶ Spec (.of Ω)} (C : TauCeti.Compactification f) (D : ℕᵒᵖ ⥤ ModSheaf X (Λ))
    (j : X ⟶ Spec (.of (fourierComponentRing (G)))) (M : (Coeff →+* ℂ) → AddChar k ℂ → ℕ → ModuleCat.{0} Coeff)
    {N E B : ℕ} (shape : HasGraphStratumSum S P Q cg C D j M N E) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (bound : UncutPatternBound S P Q cg C D j N E B ι ψ) :
    ∑ d ∈ Finset.range (2*n+1), finrank Coeff (M ι ψ d) ≤ 2^N * B := by
  classical
  obtain ⟨a,zs,num,_,points,dom,charts,sum⟩ := shape
  apply (sum ι ψ _).trans
  calc
    _ ≤ ∑ _v : Fin a.card → Bool, B := Finset.sum_le_sum fun v _ ↦ by
      split
      · rename_i hz
        apply bound a v num _ _ (charts _ hz).1 (charts _ hz).2
        · intro y hy
          apply (points y).2
          rwa [show zeroPattern a y = polynomialVanishingProfile a v from hy]
        · rw [dom]
          intro p hp
          change primePattern (G) a p ∈ zs
          rwa [show primePattern (G) a p = polynomialVanishingProfile a v from hp]
      · exact Nat.zero_le _
    _ = 2^a.card * B := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) num)

variable (cx : ∃ c, complexity S c) (pt : S.Nonempty) (nz : ∀ x ∈ S, eval x Q ≠ 0) (odd : ringChar k ≠ 2)
local notation "M₀" => polynomialConstructibleModel S P cx pt
local notation "U₀" => polynomialConstructibleModel S Q cx pt
local notation "B₀" => (U₀).unitChart
local notation "loc" => algebraMap (A) (B₀)
local notation "D" => signedTower (k := k) (loc (M₀).phase) (loc (U₀).phase) ((U₀).unitChartEtale odd nz)

/-- The numerical input for the appropriate uncut coefficient on each
cell of a geometric polynomial phase and its quadratic unit. -/
def PolynomialPatternBound (cg : complexity (G) b) (N E B : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) : Prop :=
  letI : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S pt.choose_spec⟩).toRingHom.domain_nontrivial
  letI : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  letI := base (A)
  letI := (U₀).unitChart_nontrivial nz
  letI := base (B₀)
  ((∀ x ∈ S, eval x Q = 1) → UncutPatternBound S P Q cg
    (fourierAmbientCoverModel (k := k) (K := Ω) (M₀).phase).base (fourierIntegralLevelDiagram (k := k) (M₀).phase)
    ((𝟙 _) ≫ inv (π)) N E B ι ψ) ∧
  ((¬∀ x ∈ S, eval x Q = 1) → UncutPatternBound S P Q cg ((U₀).unitCompactification odd) (D)
    (Spec.algebraMap (A) (B₀) ≫ inv (π)) N E B ι ψ)

theorem weightedSum_of_patternBound {c B : ℕ} (support : complexity S c) (cg : complexity (G) b)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (bound : let N := b*b + phaseSelectorBound n c
      let e := max b (phaseSelectorBound n c)
      PolynomialPatternBound S P Q cx pt nz odd cg N (max e (1+N*e)) B ι ψ) :
    ∑ d ∈ Finset.range (2*n+1), finrank Coeff (geometricWeightedPolynomialCompactModule S P Q cx nz odd ι ψ d) ≤
      2^(b*b + phaseSelectorBound n c) * B := by
  classical
  let : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S pt.choose_spec⟩).toRingHom.domain_nontrivial
  let : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  let := base (A)
  let := (U₀).unitChart_nontrivial nz
  let := base (B₀)
  by_cases one : ∀ x ∈ S, eval x Q = 1
  · have shape := additiveGraphStratumSum S P Q (M₀) odd support cg
    apply Eq.trans_le _ (graphSum_of_uncutBound S P Q cg _ _ _ _ shape ι ψ (bound.1 one))
    apply Finset.sum_congr rfl
    intro d _
    rw [geometricWeightedPolynomialCompactModule,dite_eq_left one]
    exact (geometricPolynomialCompactModule_onConstructibleModel S P cx pt odd ι ψ d).some.toLinearEquiv.finrank_eq
  · have shape := signedGraphStratumSum S P Q (M₀) (U₀) nz odd support cg
    apply Eq.trans_le _ (graphSum_of_uncutBound S P Q cg _ _ _ _ shape ι ψ (bound.2 one))
    apply Finset.sum_congr rfl
    intro d _
    rw [geometricWeightedPolynomialCompactModule,dite_eq_right one]

end DimensionGrowth.BettiPhaseGraph

namespace DimensionGrowth
open BettiPhaseGraph EllipticArtinSchreier

/-- Uniform estimates for the individual uncut affine graph patterns
imply BETTI for the common realization over every finite residue field
above the supplied characteristic threshold. -/
theorem uniformBetti_of_uncutPatternBounds (seed : EtaleData) (ι : Coeff →+* ℂ)
    (est : ∀ n N E : ℕ, ∃ B p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] (S : Set (Vec (Alg k) n))
      (P Q : Poly (Alg k) n) (cx : ∃ c, complexity S c) (pt : S.Nonempty) (nz : ∀ x ∈ S, eval x Q ≠ 0)
      (odd : ringChar k ≠ 2) {b : ℕ} (cg : complexity (graph S (fun x ↦ eval x P) (fun x ↦ eval x Q)) b)
      (ψ : AddChar k ℂ), p₀ < ringChar k → ψ ≠ 1 → PolynomialPatternBound S P Q cx pt nz odd cg N E B ι ψ) :
    Claim.uniformBetti ((seed.withBettiGraphRanks ι).withGeometricRanks ι) := by
  apply (uniformBetti_iff_polynomialCompactSum seed ι).mpr
  intro n c
  let u := n+2+c
  let b := u+u+u*u
  let N := b*b + phaseSelectorBound n c
  let e := max b (phaseSelectorBound n c)
  obtain ⟨B,p₀,h⟩ := est n N (max e (1+N*e))
  refine ⟨2^N*B,p₀,fun k _ _ S P Q cx nz odd ψ good size nt inf ↦ ?_⟩
  let A := geometricPolynomialPhaseWithUnit S P (fun x ↦ eval x Q)
  have support : complexity S c := Phase.nullaryDomain_complexity (A := A) size
  have cg : complexity (graph S (fun x ↦ eval x P) (fun x ↦ eval x Q)) b := complexity_nullary A size
  exact weightedSum_of_patternBound S P Q cx inf.nonempty nz odd support cg ι ψ
    (h k S P Q cx inf.nonempty nz odd cg ψ good nt)

end DimensionGrowth
