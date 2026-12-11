/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.Kummer.KummerCoverUnitSquare
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOriginalConstructibleIncidence
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalitySmallBoundaryShift

/-! Compute the original, unweighted compact module of the square-root cover
on the unit chart and on any chosen compactification of that chart. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections EtaleLinearHom FourierConstructibleCurve EndpointOrthogonality EllipticArtinSchreier
open ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ConstructiblePhaseModel
variable {k : Type} [Field k] [Fintype k] {n : ℕ} {S : Set (Vec (Alg k) n)} {v : Vec (Alg k) n → Alg k}
  (M : ConstructiblePhaseModel (k := k) S v) {Y : Scheme.{0}}
local notation "Ω" => Alg k
local notation "A" => fourierComponentRing S
local notation "Λ" => Integral k
local notation "f" => Spec.algebraMap Ω (A)
variable (j : Y ⟶ Spec (.of (fourierComponentRing S))) [IsOpenImmersion j] (inside : M.locus ⊆ Set.range j)
  (C : TauCeti.Compactification (j ≫ Spec.algebraMap (Alg k) (fourierComponentRing S)))
  (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (q : ℕ)

include inside in
def compactModuleOnSupportedChart :
    letI := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S M.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
    letI := ((algebraMap Ω (A)).comp (algebraMap k Ω)).toAlgebra
    M.compactModule odd ι ψ q ≅ (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit
      (((fourierIntegralLevelDiagram (k := k) M.phase ⋙ M.cut) ⋙ arithmeticPullback j (ModuleCat.{0} (Λ))) ⋙
        fourierCompactModuleFunctor C.j (Λ) q)) := by
  letI := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S M.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
  letI := ((algebraMap Ω (A)).comp (algebraMap k Ω)).toAlgebra
  let N := (finiteTypeAffine_hasCompactification Ω (A)).some
  let D := fourierIntegralLevelDiagram (k := k) M.phase
  let pb := arithmeticPullback j (ModuleCat.{0} (Λ))
  let cut := D ⋙ M.cut
  let top := M.compactModuleOnModel_of_curveBaseChange properCurveBaseChange N odd ι ψ q
  let rst := compactTowerOnSupportedOpen j N.j cut (fun a x outside ↦
    (M.cut_stalks (D.obj a) _ (geometricPoint x)).2 (by
      rw [geometricPoint_image]
      exact fun mem ↦ outside (inside mem))) q
  let N' := TauCeti.Compactification.ofHom (j ≫ N.j) N.p (by rw [Category.assoc,N.obj.ι_π])
  have : pb.Additive := pb.additive_of_preserves_binary_products
  let changeModel := compactModels_of_baseChange N' C (cut ⋙ pb)
    (fun a ↦ ⟨2^a.unop,pow_pos (by decide) _,
      coefficientAnnihilator_map pb (coefficientAnnihilator_map M.cut (fourierIntegralLevelDiagram_annihilator M.phase a.unop))⟩)
    (fun h _ ↦ properBaseChange_of_curves properCurveBaseChange h)
    (fun h _ ↦ properBaseChange_of_curves properCurveBaseChange h) q
  exact top ≪≫ (ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso (rst ≪≫ changeModel.some))
end ConstructiblePhaseModel

namespace Twists
variable {k : Type} [Field k] [Fintype k] {p n m b c : ℕ} (T : Twists k p n m)
  (z : Vec (Alg k) p) (w : Vec (Alg k) m) (size : T.size b) (cover : T.kummerCover.size c)
  (odd : ringChar k ≠ 2) (pt : (T.kummerCover.domain z).Nonempty)
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "Y₀" => T.kummerCover.domain z
local notation "B" => fourierComponentRing (Y₀)
local notation "I" => vanishingIdeal Ω (Y₀)
local notation "h" => T.kummerUnitIntoClosure z size odd
local notation "s" => Ideal.Quotient.mk (I) (T.kummerCover.phasePolynomial z w)
local notation "baseY" => Spec.algebraMap Ω (B)

/-- The geometric rank module in `Claim.quadraticTwistSupport` uses the same square-root cover,
cut and phase when evaluated on a compactification of its unit part. -/
def kummerCover_ordinaryCompactOnUnit (C : TauCeti.Compactification ((h) ≫ (baseY)))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (q : ℕ) :
    letI := (evaluation (Y₀) ⟨_,zeroLocus_vanishingIdeal_le _ pt.choose_spec⟩).toRingHom.domain_nontrivial
    letI := ((algebraMap Ω (B)).comp (algebraMap k Ω)).toAlgebra
    T.kummerCover.ordinaryPolynomialCompactModule cover z w odd ι ψ q ≅
      (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit
        (((fourierIntegralLevelDiagram (k := k) (s) ⋙ Deligne.chartSelector (Y₀) (𝟙 _) (Λ)) ⋙
          arithmeticPullback (h) (ModuleCat.{0} (Λ))) ⋙ fourierCompactModuleFunctor C.j (Λ) q)) := by
  letI := (evaluation (Y₀) ⟨_,zeroLocus_vanishingIdeal_le _ pt.choose_spec⟩).toRingHom.domain_nontrivial
  letI := ((algebraMap Ω (B)).comp (algebraMap k Ω)).toAlgebra
  let cx := T.kummerCover.baseFibre_complexity cover z
  let M := polynomialConstructibleModel (Y₀) (T.kummerCover.phasePolynomial z w) ⟨c,cx⟩ pt
  have inside : M.locus ⊆ Set.range (h) := M.locus_eq_schemeDomain cx ▸ T.kummerCoverDomain_in_unitChart z size odd cover
  let e := M.compactModuleOnSupportedChart (h) inside C odd ι ψ q
  have cut : M.cut = Deligne.chartSelector (Y₀) (𝟙 _) (Λ) := M.phaseChartSelector_eq _ cx
  exact (geometricPolynomialCompactModule_onConstructibleModel (Y₀) _ ⟨c,cx⟩ pt odd ι ψ q).some ≪≫
    (cut ▸ e)
end Twists
end DimensionGrowth
