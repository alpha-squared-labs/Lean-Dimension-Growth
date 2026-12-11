/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreGraph
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreSignedChart
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierBoundedPhaseGraphRank

/-! The shared bounded-phase rank on a regular graph equals compact
cohomology with the signed coefficient on its given affine chart. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.RegularTernaryCentre
open BettiPhaseGraph ConstructiblePhaseModel FourierConstructibleCurve EndpointOrthogonality EllipticArtinSchreier
open EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients KummerSign
set_option synthInstance.maxHeartbeats 230000
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {k : Type} [Field k] [Fintype k]
local notation "K" => Alg k
local notation "Λ" => Integral k
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)

variable {n : ℕ}
local notation "R₀" => Localization.Away D

private theorem weightedOnRegularGraph (D : Poly (Alg k) n) [IsDomain (Localization.Away D)] (r u : Localization.Away D)
    (S : Set (Vec K (n+2)))
    (eq : S = chartGraphPoints D ![r,u]) (cx : ∃ b, complexity S b)
    (non : S.Nonempty) (nz : ∀ x ∈ S, eval x (coordinate (k:=k) (n:=n) 1) ≠ 0)
    (et : Algebra.Etale (Localization.Away D) (Cover u)) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    ∃ C : TauCeti.Compactification (Spec.algebraMap K (Localization.Away D)), ∀ i,
      Module.finrank Coeff (geometricWeightedPolynomialCompactModule S (coordinate 0) (coordinate 1) cx nz odd ι ψ i) =
        compactTowerRank C.j (signedTower (k:=k) r u et) ι ψ i := by
  subst S
  let S := chartGraphPoints D ![r,u]
  let e := chartGraphLocalizationEquiv D ![r,u]
  let M := polynomialConstructibleModel (k:=k) S (coordinate 0) cx non
  let U := polynomialConstructibleModel (k:=k) S (coordinate 1) cx non
  have coord (i : Fin 2) : e (algebraMap _ _ (Ideal.Quotient.mk (vanishingIdeal K S) (coordinate (k:=k) i))) = ![r,u] i :=
    (chartGraphLocalizationEquiv_mk D ![r,u] _).trans ((aeval_X _ _).trans (Fin.append_right _ _ _))
  obtain ⟨C,comp⟩ := signedOnAffineChart M U (rename (Fin.castAdd 2) D) (chartGraph_principal D ![r,u])
    nz odd ι ψ e r u et (coord 0) (coord 1)
  exact ⟨C,fun i ↦ (Fourier.weightedPolynomialSignedIso S _ _ cx nz non odd ι ψ i).toLinearEquiv.finrank_eq.trans (comp i)⟩

/-- On a nonempty geometric fibre with the indicated joint graph, all
branches of the public rank are computed by one compactification of the
given affine principal open. The same compactification works in all degrees. -/
theorem referenceRank_onRegularGraph (D : Poly (Alg k) n) [IsDomain (Localization.Away D)] (r u : Localization.Away D)
    {p b : ℕ} (Z : Phase k p n) (size : Z.bounded b) (z : Vec K p)
    (non : (Z.domain z).Nonempty) (eq : graph (Z.domain z) (Z.value z) (Z.unit z) = chartGraphPoints D ![r,u])
    (et : Algebra.Etale (Localization.Away D) (Cover u)) (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ) :
    ∃ C : TauCeti.Compactification (Spec.algebraMap K (Localization.Away D)), ∀ i,
      referenceEtale.rank Z ψ z i = compactTowerRank C.j (signedTower (k:=k) r u et) geometricCoefficientEmbedding ψ i := by
  let F := Z.geometricFibre z
  let small := Z.geometricFibre_bounded size z
  let S := graph (Z.domain z) (Z.value z) (Z.unit z)
  have cx : ∃ c,complexity S c := ⟨_,complexity_nullary F small⟩
  obtain ⟨v,hv⟩ := non
  have pt : S.Nonempty := ⟨_,section_mem _ _ _ v hv⟩
  obtain ⟨C,calcRank⟩ := weightedOnRegularGraph D r u S eq cx pt (unit_nonzero F small) et odd geometricCoefficientEmbedding ψ
  exact ⟨C,fun i ↦ (Fourier.boundedPhase_graphRank Z size odd referenceEtaleGraphSeed geometricCoefficientEmbedding ψ z i).trans (calcRank i)⟩

end DimensionGrowth.RegularTernaryCentre
