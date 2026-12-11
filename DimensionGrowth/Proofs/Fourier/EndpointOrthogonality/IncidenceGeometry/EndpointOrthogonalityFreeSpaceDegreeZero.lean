/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityRelativeAffineLineDegreeZero
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitChartCompactLine

/-! The zero-degree relative compact group of an endpoint with at least one free
coordinate vanishes over the entire parameter chart, including the closed incidence
locus and nonreduced parameter rings. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (ι : Type) [Nonempty ι] (B : Scheme.{0})
local notation "pr" Y:arg => (𝔸(ι; Y) ↘ Y)
variable {Λ : Type} [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ

/-- A positive-dimensional relative affine space has zero ordinary compact direct
image with any locally constant module coefficients over any base scheme. -/
theorem affineSpace_compactPush_zero (T : TauCeti.Compactification (pr B))
    (F : Sheaf (𝔸(ι; B)).smallEtaleTopology M) {P : ObjectProperty M}
    (lisse : F.IsLocallyConstantIn _ P) :
    IsZero ((EtaleBaseChange.push T.p Λ).obj ((extensionByZero T.j Λ).obj F)) := by
  apply directImage_zero_of_geometricSections
  intro Ω field sep s
  let S := Spec (.of Ω)
  let h := AffineSpace.isPullback_map (n:=ι) s
  have : IrreducibleSpace (pullback (pr B) s : Scheme.{0}) :=
    h.isoPullback.hom.homeomorph.irreducibleSpace_iff.mp (inferInstanceAs (IrreducibleSpace (𝔸(ι; S))))
  have nonproper : ¬ IsProper (pullback.snd (pr B) s) := by
    intro proper
    have p : IsProper (h.isoPullback.hom ≫ pullback.snd (pr B) s) := inferInstance
    have : IsProper (pr S) := h.isoPullback_hom_snd ▸ p
    have : IsFinite (pr S) := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨this,inferInstance⟩
    exact AffineSpace.not_isIntegralHom (n:=ι) S inferInstance
  let C := T.baseChange s
  let a := pullback.fst (pr B) s
  let G := (arithmeticPullback a M).obj F
  let e := (extensionByZeroArithmeticIso (T.isPullback_baseChange s) Λ).app F
  have z := extensionByZero_globalSections_isZero C.j
    (exists_boundary_specialization C nonproper) G (arithmeticPullback_locallyConstant M a F lisse)
  exact z.of_iso (((sheafSections C.Xbar.smallEtaleTopology M).obj (op (baseObject C.Xbar))).mapIso e)

section
variable (K : Type) [CommRing K] (d : ℕ) [Nonempty (Fin d)]
local notation "π" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* Poly K d))

/-- Polynomial coordinates give the same zero-degree vanishing for any
compactification of Spec K[x₁,…,x_d] and any locally constant coefficients. -/
theorem polynomialSpace_relativeDegreeZero (T : TauCeti.Compactification (π))
    (F : Sheaf (Spec (.of (Poly K d))).smallEtaleTopology M) {P : ObjectProperty M}
    (lisse : F.IsLocallyConstantIn _ P) : IsZero ((chartCompactHigherImage T Λ 0).obj F) := by
  let e := AffineSpace.SpecIso (Fin d) (.of K)
  let B := Spec (.of K)
  let p := (𝔸(Fin d; B) ↘ B)
  have w : e.hom ≫ π = p := by
    rw [← e.eq_inv_comp]
    exact (AffineSpace.SpecIso_inv_over (n:=Fin d) (.of K)).symm
  let C := T.precomp e.hom w
  let G := (arithmeticPullback e.hom M).obj F
  let u := compactInteriorIso T e.hom w Λ F
  have z := affineSpace_compactPush_zero (Fin d) B C G (arithmeticPullback_locallyConstant M e.hom F lisse)
  have := etaleDirectImage_rightAdjoint T.p M
  exact (z.of_iso ((EtaleBaseChange.push T.p Λ).mapIso u)).of_iso
    ((EtaleBaseChange.push T.p Λ).rightDerivedZeroIsoSelf.app _)
end

end DimensionGrowth.EndpointOrthogonality
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality ArtinSchreierTwist EtaleCompactSections
attribute [local instance] chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} [Nonempty (Fin f)] (E : Endpoint k n f t)
  (h l : Vec k n) (D : Chart (Alg k) (t+2)) {Λ : Type} [CommRing Λ] (ψ : AddChar k Λ)
  [Nontrivial (chartRing D)] (T : TauCeti.Compactification (freeChartProjection D f))
local notation "F" => E.freeChartCharacter h l D Λ ψ

/-- Degree zero of the original compact higher direct image vanishes before
stratifying the parameters or choosing a nonzero coefficient. -/
theorem freeChart_relativeDegreeZero :
    IsZero ((chartCompactHigherImage T Λ 0).obj (F)) := by
  exact polynomialSpace_relativeDegreeZero (chartRing D) f T (F)
    (characterSheaf_isLocallyConstant (MvPolynomial.map (chartMap D) (E.freeVariablePolynomial h l))
      (finiteEtale_fibre k _ _).1 ψ)

end DimensionGrowth.Endpoint
