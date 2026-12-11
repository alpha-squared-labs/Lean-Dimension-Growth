/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphOpenCoordinates
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenGeometricRank
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProperCurveInput

/-! The compact module of an untwisted polynomial phase on a locally closed
domain is unchanged when its phase and its auxiliary function become coordinates
on their joint graph. The comparison uses the same integral tower at every
precision and the same specialization to the chosen additive character. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Topology
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom FourierConstructibleCurve ArtinSchreierTwist.FiniteCoefficients
open EndpointOrthogonality EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] {n : ℕ} (S : Set (Vec (Alg k) n)) (P Q : Poly (Alg k) n)
local notation "Ω" => Alg k
local notation "G" => graph S (fun x ↦ eval x P) (fun x ↦ eval x Q)
local notation "A" => fourierComponentRing S
local notation "B" => fourierComponentRing G
local notation "I" => vanishingIdeal Ω S
local notation "J" => vanishingIdeal Ω G
local notation "π" => projection S P Q
local notation "Λ" => Integral k
local notation "X₀" => (coordinate (k := k) (n := n) 0)
local notation "base₁" => ((algebraMap Ω (A)).comp (algebraMap k Ω)).toAlgebra
local notation "base₂" => ((algebraMap Ω (B)).comp (algebraMap k Ω)).toAlgebra

omit [Fintype k] in
theorem graph_nonempty (pt : S.Nonempty) : (G).Nonempty :=
  ⟨_,section_mem S _ _ pt.choose pt.choose_spec⟩

/-- Naturality of the entire Artin–Schreier tower on the two affine closures. -/
@[no_expose] def additiveTower (pt : S.Nonempty) :
    letI : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S pt.choose_spec⟩).toRingHom.domain_nontrivial
    letI : Nontrivial (B) := (coordinateRingEquiv S P Q).toRingEquiv.symm.toRingHom.domain_nontrivial
    letI := base₁
    letI := base₂
    fourierIntegralLevelDiagram (k := k) (Ideal.Quotient.mk (I) P) ⋙ arithmeticPullback (π) (ModuleCat.{0} (Λ)) ≅
      fourierIntegralLevelDiagram (k := k) (Ideal.Quotient.mk (J) (X₀)) := by
  letI : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S pt.choose_spec⟩).toRingHom.domain_nontrivial
  letI : Nontrivial (B) := (coordinateRingEquiv S P Q).toRingEquiv.symm.toRingHom.domain_nontrivial
  letI := base₁
  letI := base₂
  exact phaseCoordinatePullback (projectionPull S P Q).toRingHom
    (fun x ↦ (projectionPull S P Q).commutes (algebraMap k Ω x)) _ _ (coordinateRingEquiv_phase S P Q 0)

variable (cx : ∃ b, complexity S b) (cg : ∃ b, complexity (graph S (fun x ↦ eval x P) (fun x ↦ eval x Q)) b) (pt : S.Nonempty)
local notation "M₀" => polynomialConstructibleModel S P cx pt
local notation "M₁" => polynomialConstructibleModel (G) (X₀) cg (graph_nonempty S P Q pt)

omit [Fintype k] in
theorem interior_preimage : ((M₁).interiorOpen : Set (Spec (.of (B)))) = (π) ⁻¹' ((M₀).interiorOpen : Set _) := by
  change interior (fourierSchemeDomain (G) cg.choose_spec) = (π) ⁻¹' interior (fourierSchemeDomain S cx.choose_spec)
  rw [coordinateRingEquiv_domain S P Q cx.choose_spec cg.choose_spec,
    (π).isOpenEmbedding.isOpenMap.preimage_interior_eq_interior_preimage (π).continuous]

private theorem onOpen (h : IsOpen (M₀).locus)
    (C : TauCeti.Compactification ((M₀).interiorOpen.ι ≫ Spec.algebraMap Ω (A))) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    Nonempty (geometricPolynomialCompactModule S P cx odd ι ψ i ≅ (M₀).openModelCompactModule C ι ψ i) := by
  classical
  obtain ⟨low,high⟩ := (M₀).geometricOpenModels_agree h properCurveBaseChange C odd ι ψ i
  unfold geometricPolynomialCompactModule
  rw [dite_eq_left pt]
  split
  · rename_i dim
    rw [Subsingleton.elim (polynomialOpenModel S P cx pt dim) ((M₀).toOpenPhaseModel h)]
    exact low
  · exact high

/-- Compact groups of the two interiors on the original proper model
and its transport to graph coordinates, including the coefficient limit. -/
theorem graphInterior_compact (C : TauCeti.Compactification ((M₀).interiorOpen.ι ≫ Spec.algebraMap Ω (A)))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    ∃ C' : TauCeti.Compactification ((M₁).interiorOpen.ι ≫ Spec.algebraMap Ω (B)),
      Nonempty ((M₀).openModelCompactModule C ι ψ i ≅ (M₁).openModelCompactModule C' ι ψ i) := by
  let e := projectedOpenIso (π) (M₀).interiorOpen (M₁).interiorOpen (interior_preimage S P Q cx cg pt)
  have fac : e.hom ≫ (M₀).interiorOpen.ι = (M₁).interiorOpen.ι ≫ (π) := projectedOpenIso_fac (π) _ _ (interior_preimage S P Q cx cg pt)
  have base_eq : e.hom ≫ (M₀).interiorOpen.ι ≫ Spec.algebraMap Ω (A) =
      (M₁).interiorOpen.ι ≫ Spec.algebraMap Ω (B) := by
    rw [← Category.assoc,fac,Category.assoc,projection_over]
  refine ⟨C.precomp e.hom base_eq,?_⟩
  letI : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S pt.choose_spec⟩).toRingHom.domain_nontrivial
  letI : Nontrivial (B) := (coordinateRingEquiv S P Q).toRingEquiv.symm.toRingHom.domain_nontrivial
  letI := base₁
  letI := base₂
  let D := fourierIntegralLevelDiagram (k := k) (Ideal.Quotient.mk (I) P)
  let T := fourierIntegralLevelDiagram (k := k) (Ideal.Quotient.mk (J) (X₀))
  let cmp := openCompactTower (π) (M₀).interiorOpen (M₁).interiorOpen (interior_preimage S P Q cx cg pt)
    D T (additiveTower S P Q pt) C.j i
  exact ⟨(ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso cmp)⟩

/-- In all degrees and all dimensions the unweighted compact modules on a
locally closed polynomial support agree with their linear graph models. -/
theorem polynomialCompact_graph_of_open (h : IsOpen (M₀).locus)
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    Nonempty (geometricPolynomialCompactModule S P cx odd ι ψ i ≅
      geometricPolynomialCompactModule (G) (X₀) cg odd ι ψ i) := by
  have h' : IsOpen (M₁).locus := by
    change IsOpen (fourierSchemeDomain (G) cg.choose_spec)
    rw [coordinateRingEquiv_domain S P Q cx.choose_spec cg.choose_spec]
    exact h.preimage (π).continuous
  let C := fourierConstructibleCompactification (I) (M₀).interiorOpen
  obtain ⟨C',⟨transport⟩⟩ := graphInterior_compact S P Q cx cg pt C ι ψ i
  exact ⟨(onOpen S P cx pt h C odd ι ψ i).some ≪≫ transport ≪≫
    (onOpen (G) (X₀) cg (graph_nonempty S P Q pt) h' C' odd ι ψ i).some.symm⟩

end DimensionGrowth.BettiPhaseGraph
