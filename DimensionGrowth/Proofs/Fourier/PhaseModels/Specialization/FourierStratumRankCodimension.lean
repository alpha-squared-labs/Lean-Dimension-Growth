/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierUniformStratumRanks
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierStratumChart
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteFibreRank

/-! The Fourier support estimate on a fixed locally closed source
stratum, computed using its reduced affine equation model. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Twists
open DimensionGrowth.Fourier BettiPhaseGraph EllipticArtinSchreier EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {n p m b : ℕ} (T : Twists k p n m)
    (size : T.size b) (z : Vec (Alg k) p) (pt : (T.domain z).Nonempty)
local notation "Ω" => Alg k
local notation "dom" => T.domain z
local notation "Q" => fourierComponentRing (dom)
local notation "V" => Spec (.of (Q))
local notation "model" w:arg => T.constructiblePhaseModel size z w pt
local notation "Λ" => Integral k
local notation "scalars" R:arg => ((algebraMap Ω R).comp (algebraMap k Ω)).toAlgebra
local notation "cc" w:arg => (fourierAmbientCoverModel (k := k) (K := Ω) (model w).phase).base
local notation "tower" w:arg => fourierIntegralLevelDiagram (k := k) (model w).phase

/-- For each admitted zero pattern the full uncut rank in the original
proper model satisfies the bound for the dimension of the ambient domain. -/
theorem stratumRankCodimension (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (fib : T.finiteFibres) (t : Finset (Poly Ω n)) (v : Fin t.card → Bool)
    (admit : ∀ y, zeroPattern t y = polynomialVanishingProfile t v → y ∈ dom)
    (e d : ℕ) (dim : affineDim (dom) = e) (high : e ≤ d) :
    letI := Deligne.phaseCoordinateRing_nontrivial (model 0)
    letI := Deligne.geometricTwo_neZero odd
    letI := scalars (Q)
    codimAtLeast {w | uncutStratumRank (polynomialTestOpens (dom) (𝟙 (V)) t) (cc w) (tower w) v d ι ψ ≠ 0} (d-e) := by
  let := Deligne.phaseCoordinateRing_nontrivial (model 0)
  let := Deligne.geometricTwo_neZero odd
  let := scalars (Q)
  let prof := polynomialVanishingProfile t v
  let R := Poly Ω (n+1) ⧸ (patternIdeal t prof).radical
  let sub := (polynomialStratum_pattern (dom) (𝟙 (V)) t v).1
  let φ := reducedPatternMap t prof (dom) sub admit
  have lands : {a | primePattern (dom) t a = prof} ⊆ Set.range (𝟙 (V)) := fun a _ ↦ ⟨a,rfl⟩
  let u := presentedStratumImmersion (dom) (𝟙 (V)) t v lands admit
  have eq : Spec.map (CommRingCat.ofHom φ.toRingHom) = u := by
    simpa only [Category.comp_id] using (presentedStratum_fac (dom) (𝟙 (V)) t v lands admit).symm
  let q := Ideal.Quotient.mkₐ Ω (vanishingIdeal Ω (dom))
  let x : Fin n → R := fun i ↦ φ (q (X i))
  let C := fun w : Vec Ω m ↦ cc w
  have qc (w : Vec Ω m) : QuasiCompact (u ≫ (C w).j) := quasiCompact_of_noetherianSpace_source _
  let C' := fun w : Vec Ω m ↦ affineStratumCompactification (C w) u (eq ▸ scalarMap_over φ)
  let pb := arithmeticPullback u (ModuleCat.{0} (Λ))
  have cmp (w : Vec Ω m) := uncutStratumRank_eq_presented (dom) (𝟙 (V)) t v lands admit (C w) (tower w) d ι ψ
  rcases subsingleton_or_nontrivial R with small | large
  · have : IsEmpty (Spec (.of R)) := inferInstanceAs (IsEmpty (PrimeSpectrum R))
    apply Or.inl
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w bad
    exact bad ((cmp w).trans (compactTowerRank_empty (C' w).j ((tower w) ⋙ pb) ι ψ d))
  · let := scalars R
    let := IsScalarTower.of_algebraMap_eq' (R := k) (S := Ω) (A := R) rfl
    obtain ⟨inj,inside⟩ := reducedPattern_coordinatePoints (dom) t prof sub admit
    have cap := (reducedPattern_dimension_le (dom) t prof sub admit).trans dim.le
    have bound := T.chartOutput_compactRankCodimension ι ψ z x odd nt fib inj inside C' e d cap high
    have ev : φ.comp q = aeval x := by
      ext i
      exact (MvPolynomial.aeval_X (R := Ω) x i).symm
    have rank (w : Vec Ω m) : uncutStratumRank (polynomialTestOpens (dom) (𝟙 (V)) t) (C w) (tower w) v d ι ψ =
        compactTowerRank (C' w).j (fourierIntegralLevelDiagram (k := k) (aeval x (T.phasePolynomial z w))) ι ψ d := by
      apply (cmp w).trans
      exact compactTowerRank_congr (C' w).j
        (additiveCoordinatesTower φ u eq (model w).phase _ (DFunLike.congr_fun ev _)) ι ψ d
    change codimAtLeast {w | uncutStratumRank (polynomialTestOpens (dom) (𝟙 (V)) t) (C w) (tower w) v d ι ψ ≠ 0} (d-e)
    simpa only [rank] using bound

end DimensionGrowth.Twists
