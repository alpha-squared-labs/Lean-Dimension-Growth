/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedChartCodimension
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedStratumRanks
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierStratumChart

/-! Ordinary support of each nontrivially weighted constructible stratum. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Twists
open scoped Classical
open DimensionGrowth.Fourier EndpointOrthogonality BettiPhaseGraph EtaleCompactSections EtaleLinearHom FourierConstructibleCurve
open ConstructiblePhaseModel EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients KummerSign
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {n p m b : ℕ} (T : Twists k p n m)
    (size : T.size b) (z : Vec (Alg k) p) (pt : (T.domain z).Nonempty)
local notation "Ω" => Alg k
local notation "dom" => T.domain z
local notation "Q" => fourierComponentRing (dom)
local notation "source" => T.baseFibre_complexity size z
local notation "cx" => Exists.intro b (source)
local notation "U₀" => polynomialConstructibleModel (dom) (T.kummerUnitPolynomial z) (cx) pt
local notation "P" w:arg => polynomialConstructibleModel (dom) (T.phasePolynomial z w) (cx) pt
local notation "B₀" => (U₀).unitChart
local notation "loc" => algebraMap (Q) (B₀)
local notation "f" => Spec.algebraMap (Q) (B₀)
local notation "nz" => T.kummerUnitPolynomial_nonzero z size
local notation "Λ" => Integral k
local notation "scalars" R:arg => ((algebraMap Ω R).comp (algebraMap k Ω)).toAlgebra
variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
local notation "D" w:arg => signedTower (k := k) (loc (P w).phase) (loc (U₀).phase) ((U₀).unitChartEtale odd (nz))

/-- The spectrum of the reduced equation ring maps into the principal
unit chart. Pullback along that map identifies both coefficients of the
original signed tower for all frequencies at once. -/
theorem signedStratumRankCodimension (nt : ψ ≠ 1) (fib : T.finiteFibres)
    (t : Finset (Poly Ω n)) (v : Fin t.card → Bool)
    (admit : ∀ y, zeroPattern t y = polynomialVanishingProfile t v → y ∈ dom)
    (onSupport : {a | primePattern (dom) t a = polynomialVanishingProfile t v} ⊆ fourierSchemeDomain (dom) (source))
    (e d : ℕ) (dim : affineDim (dom) = e) (high : e ≤ d) :
    letI := (U₀).unitChart_nontrivial (nz)
    letI := scalars (B₀)
    codimAtLeast {w | uncutStratumRank (polynomialTestOpens (dom) (f) t) ((U₀).unitCompactification odd)
      (D w) v d ι ψ ≠ 0} (d-e) := by
  let := (U₀).unitChart_nontrivial (nz)
  let := scalars (B₀)
  let prof := polynomialVanishingProfile t v
  let R := Poly Ω (n+1) ⧸ (patternIdeal t prof).radical
  let sub := (polynomialStratum_pattern (dom) (f) t v).1
  let φ := reducedPatternMap t prof (dom) sub admit
  have lands : {a | primePattern (dom) t a = prof} ⊆ Set.range (f) := by
    apply onSupport.trans
    rw [show Set.range (f) = (PrimeSpectrum.basicOpen (U₀).phase : Set (PrimeSpectrum (Q))) from
      PrimeSpectrum.localization_away_comap_range _ (U₀).phase]
    apply fourierSchemeDomain_subset_of_closedPoints _ (fourierSchemeDomain_constructible _ (source))
      PrimeSpectrum.isConstructible_basicOpen
    intro y hy
    have on := (affinePoint_mem_fourierSchemeDomain _ (source) y).mp hy
    change evaluation (dom) y (U₀).phase ≠ 0
    rw [(U₀).evaluation_eq y on]
    exact (nz) y.val on
  let s := presentedStratumImmersion (dom) (f) t v lands admit
  let h := (Spec.preimage s).hom
  have base (b : Q) : h ((loc) b) = φ b := by
    have a := congrArg Spec.preimage (presentedStratum_fac (dom) (f) t v lands admit)
    simp only [Spec.preimage_comp,Spec.algebraMap,Spec.preimage_map] at a
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom a) b
  let l := IsScalarTower.toAlgHom Ω (Q) (B₀)
  have scalar (c : Ω) : h (algebraMap Ω (B₀) c) = algebraMap Ω R c := by
    rw [← l.commutes c]
    exact (base _).trans (φ.commutes c)
  let h' : (B₀) →ₐ[Ω] R := { h with commutes' := scalar }
  have eq : Spec.map (CommRingCat.ofHom h'.toRingHom) = s := Spec.map_preimage _
  let q := Ideal.Quotient.mkₐ Ω (vanishingIdeal Ω (dom))
  let x : Fin n → R := fun i ↦ φ (q (X i))
  let C := (U₀).unitCompactification odd
  have : QuasiCompact (s ≫ C.j) := quasiCompact_of_noetherianSpace_source _
  let C' := affineStratumCompactification C s (eq ▸ scalarMap_over h')
  let pb := arithmeticPullback s (ModuleCat.{0} (Λ))
  have cmp (w : Vec Ω m) := uncutStratumRank_eq_presented (dom) (f) t v lands admit C (D w) d ι ψ
  rcases subsingleton_or_nontrivial R with small | large
  · have : IsEmpty (Spec (.of R)) := inferInstanceAs (IsEmpty (PrimeSpectrum R))
    exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun w bad ↦
      bad ((cmp w).trans (compactTowerRank_empty C'.j ((D w) ⋙ pb) ι ψ d)))
  · let := scalars R
    let := IsScalarTower.of_algebraMap_eq' (R := k) (S := Ω) (A := R) rfl
    have := Deligne.geometricTwo_neZero odd
    let u := h' (loc (U₀).phase)
    have unit : IsUnit u := (IsLocalization.Away.algebraMap_isUnit (U₀).phase).map h'
    have two : IsUnit (2:R) := by simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (NeZero.ne (2:Ω))).map (algebraMap Ω R)
    let et := (cover_finiteEtale u unit two).1
    obtain ⟨inj,inside⟩ := reducedPattern_coordinatePoints (dom) t prof sub admit
    have cap := (reducedPattern_dimension_le (dom) t prof sub admit).trans dim.le
    have bound := T.chartOutput_signedRankCodimension ι ψ z x u et unit odd nt fib inj inside (fun _ ↦ C') e d cap high
    have ev : φ.comp q = aeval x := by
      ext i
      exact (MvPolynomial.aeval_X (R := Ω) x i).symm
    have rank (w : Vec Ω m) : uncutStratumRank (polynomialTestOpens (dom) (f) t) C (D w) v d ι ψ =
        compactTowerRank C'.j (signedTower (k := k) (aeval x (T.phasePolynomial z w)) u et) ι ψ d := by
      apply (cmp w).trans
      exact compactTowerRank_congr C'.j (signedCoordinatesTower h' s eq _ _ _ _
        ((base (P w).phase).trans (DFunLike.congr_fun ev _)) rfl _ et) ι ψ d
    change codimAtLeast {w | uncutStratumRank (polynomialTestOpens (dom) (f) t) C (D w) v d ι ψ ≠ 0} (d-e)
    simpa only [rank] using bound

end DimensionGrowth.Twists
