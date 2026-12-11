/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperAffineOpen
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilChartVanishing
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySupportedGeometricRank
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityPhaseCoordinatePullback
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProperCurveInput
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiReducedPatternPresentation

/-! Compute the module in the Katz cutoff on a compactification of the
original geometric equation quotient. Nilpotents in the pencil chart and
the dimension branches in the definition of geometric rank are allowed. -/
@[expose] public noncomputable section
open MvPolynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Katz
open EndpointOrthogonality EtaleLinearHom EtaleCompactSections EllipticArtinSchreier FourierConstructibleCurve
open ArtinSchreierTwist.FiniteCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
local notation "Ω" => Alg k
local notation "Λ" => Integral k

omit [Fintype k] in
theorem dehomogenizeLast_geometric (P : Poly k (n+1)) :
    geometric (PencilSections.dehomogenizeLast P) = PencilSections.dehomogenizeLast (geometric P) := by
  let φ := algebraMap k Ω
  let ψ := MvPolynomial.map (σ := Fin n) φ
  have coeff : (algebraMap Ω (Poly Ω n)).comp φ = ψ.comp (algebraMap k (Poly k n)) :=
    by simp [ψ,MvPolynomial.algebraMap_eq]
  change ψ (aeval (Fin.snoc X 1) P) = _
  rw [map_aeval_eq_aeval_map φ ψ coeff]
  apply congrArg (fun t ↦ aeval t (geometric P))
  funext i
  cases i using Fin.lastCases <;> simp [ψ]

variable (Q F : Poly k (n+1)) (v : Vec k n)
local notation "J" => affineChartIdeal (geometric Q) (geometric F)
local notation "A" => Poly Ω n ⧸ J
local notation "S" => pencilChartDomain Q F
local notation "I" => vanishingIdeal Ω S
local notation "B" => fourierComponentRing S
local notation "L" => geometric (linForm v)
local notation "base" T:arg => ((algebraMap Ω T).comp (algebraMap k Ω)).toAlgebra

omit [Fintype k] in
theorem pencilChart_zeroLocus : zeroLocus Ω J = S := by
  rw [affineChartIdeal,zeroLocus_span]
  ext z
  simp [pencilChartDomain,aeval_eq_eval,dehomogenizeLast_geometric]

omit [Fintype k] in
theorem pencilChart_radical : (J).radical = I := by
  rw [← pencilChart_zeroLocus,vanishingIdeal_zeroLocus_eq_radical]

private def reduction : A →ₐ[Ω] B := Ideal.Quotient.factorₐ Ω ((pencilChart_radical Q F) ▸ (J).le_radical)
local notation "π" => reduction Q F
local notation "i₀" => Spec.map (CommRingCat.ofHom (π).toRingHom)

omit [Fintype k] in
private theorem reduction_onto : Function.Surjective (PrimeSpectrum.comap (π).toRingHom) := by
  have onto {P H : Ideal (Poly Ω n)} (w : P.radical = H) :
      Function.Surjective (PrimeSpectrum.comap (Ideal.Quotient.factor (w ▸ P.le_radical))) := by
    subst H
    exact BettiPhaseGraph.reduction_comap_surjective _
  exact onto (pencilChart_radical Q F)

private def topCutIso (X : Scheme.{0}) (R : Type) [CommRing R] :
    parameterOpenCut (⊤ : X.Opens) R ≅ 𝟭 _ := by
  let u := (⊤ : X.Opens).ι
  let η := (extensionByZeroAdjunction (R := R) u).counit
  have (G : ModSheaf X R) : IsIso (η.app G) :=
    extensionByZeroCounit_isIso_of_boundary u G (fun x hx ↦ (hx ⟨⟨x,trivial⟩,rfl⟩).elim)
  have := NatIso.isIso_of_isIso_app η
  exact Functor.isoWhiskerRight (arithmeticPullbackOpenRestriction (ModuleCat.{0} R) u) _ ≪≫ asIso η

/-- The compact group used for the rank cutoff is the specialized inverse
limit of the regular phase tower on the possibly nonreduced pencil chart. -/
theorem pencilChartCompact_onAffine (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3)
    (pt : (S).Nonempty) [Nontrivial A] (C : TauCeti.Compactification (Spec.algebraMap Ω A))
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    let := base A
    Nonempty (pencilChartCompact Q F v hq hf odd ι ψ d ≅
      (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit
        (fourierIntegralLevelDiagram (k := k) (Ideal.Quotient.mk J L) ⋙ fourierCompactModuleFunctor C.j (Λ) d))) := by
  let := base A
  let : Nontrivial B := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le _ pt.choose_spec⟩).toRingHom.domain_nontrivial
  let := base B
  let T := fourierIntegralLevelDiagram (k := k) (Ideal.Quotient.mk J L)
  have : IsClosedImmersion (i₀) := IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.factor_surjective ((pencilChart_radical Q F) ▸ (J).le_radical))
  have base_eq : (i₀) ≫ Spec.algebraMap Ω A = Spec.algebraMap Ω B := by
    rw [Spec.algebraMap,Spec.algebraMap,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (π).commutes))
  have mask (z : zeroLocus Ω I) : (i₀) (affinePoint S z) ∈ (⊤ : (Spec (.of A)).Opens) ↔ z.val ∈ S := by
    apply iff_of_true trivial
    exact (Set.ext_iff.mp (pencilChart_zeroLocus Q F) z.val).mp
      (zeroLocus_anti_mono ((pencilChart_radical Q F) ▸ (J).le_radical) z.property)
  let phase := phaseCoordinatePullback (π).toRingHom (fun x ↦ (π).commutes (algebraMap k Ω x))
    (Ideal.Quotient.mk J L) (Ideal.Quotient.mk I L) rfl
  have : QuasiCompact ((i₀) ≫ C.j) := quasiCompact_of_noetherianSpace_source _
  obtain ⟨e⟩ := supportedGeometricRank S L (pencilChart_constructible Q F hq hf) pt
    (Spec.algebraMap Ω A) (i₀) base_eq ⊤ (fun x _ ↦ reduction_onto Q F x) mask T phase C properCurveBaseChange odd ι ψ d
  let clear := Functor.isoWhiskerRight (Functor.isoWhiskerLeft T (topCutIso (Spec (.of A)) (Λ)))
    (fourierCompactModuleFunctor C.j (Λ) d)
  exact ⟨e.symm ≪≫ (ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso clear)⟩

end DimensionGrowth.Katz
