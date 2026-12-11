/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityConstructibleChartCompactModule
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityIncidenceCutBoundary

/-! The actual `Claim.nonsplitOrthogonality` modules are represented on a single incidence chart by
the residual phase and the two original, independently defined cut trees. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality Deligne EtaleCompactSections EtaleLinearHom FourierConstructibleCurve
  EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] chartCoefficientAlgebra
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
    (h l : Vec k n) (pair : Bool) (size : ∃ b, complexity E.openSet b)
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "T" => E.scalarZeroSection ⁻¹' E.originalScalarDomain h pair
local notation "S" => (E.reduced h l pair).domain 0
variable (D : Chart (Alg k) (t+2)) (den : D.inequations = []) (eqs : chartEquations D = vanishingIdeal (Alg k) (E.scalarZeroSection ⁻¹' E.originalScalarDomain h pair))
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "sp" x:arg => Spec.map (CommRingCat.ofHom x)
local notation "a" => sp (chartMap (Z))
local notation "P" => E.scalarSlicePolynomial h l 0
local notation "reducedTree" => (canonicalSupportCut Ω (S) (t+2+1)).pull (a)
local notation "originalTree" => ((canonicalSupportCut Ω (T) (2+n+1)).pull (sp (chartMap D))).pull
  (affineIncidenceParameterInclusion D (E.freeCoefficientPolynomial h l))

include den eqs in
omit [Fintype k] in
theorem reducedDomain_subset_incidenceChart : (S) ⊆ (Z).carrier := by
  intro z hz
  obtain ⟨mask,zero⟩ := (E.reduced_domain_coefficient h l pair z).mp hz
  apply (incidenceChart_carrier ..).mpr
  refine ⟨⟨fun p hp ↦ ?_,by simp only [den,List.not_mem_nil,IsEmpty.forall_iff,implies_true]⟩,?_⟩
  · have mem : p ∈ chartEquations D := Ideal.subset_span hp
    rw [eqs] at mem
    exact mem z mask
  · intro i
    rw [E.freeCoefficientPolynomial_eval,zero]
    rfl

include den eqs in
/-- The reduced compact module uses its own canonical tree and the same
possibly nonreduced incidence chart and compactification as the original. -/
theorem reducedScalarCompact_onIncidenceTree [Nontrivial (chartRing (Z))]
    (C : TauCeti.Compactification (sp ((chartMap (Z)).comp MvPolynomial.C)))
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (q : ℕ) :
    Nonempty (E.reducedScalarCompactModule h l pair size odd ι ψ q ≅
      (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit
        ((fourierIntegralLevelDiagram (k := k) (chartMap (Z) (P)) ⋙ (reducedTree).selector (Λ)) ⋙
          fourierCompactModuleFunctor C.j (Λ) q))) :=
  constructibleChartCompactModule (Z) (S) den (E.reducedDomain_subset_incidenceChart h l pair D den eqs)
    (P) (E.reducedDomain_constructible h l pair size) C odd ι ψ q

include den eqs in
/-- Agreement off a closed discrepancy of dimension at most d transfers
the original endpoint module to the independently computed reduced module
in every degree strictly greater than 2d+1 after the free-coordinate shift. -/
theorem scalarCompactShift_of_incidenceCutBoundary [Nontrivial (chartRing D)] [Nontrivial (chartRing (Z))]
    (pt : (E.originalScalarDomain h pair).Nonempty)
    (C : TauCeti.Compactification (affineChartStructuralMap D f))
    (V : TauCeti.Compactification (sp ((chartMap (Z)).comp MvPolynomial.C)))
    {U B : Scheme.{0}} (u : U ⟶ Spec (.of (chartRing (Z)))) [IsOpenImmersion u]
    (i : B ⟶ Spec (.of (chartRing (Z)))) [IsClosedImmersion i]
    (out : Set.range i = (Set.range u)ᶜ) (d : ℕ) (dim : topologicalKrullDim B ≤ d)
    (agree : ((originalTree).pull u).selector (Λ) ≅ ((reducedTree).pull u).selector (Λ))
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (q : ℕ) (high : 2*d+1 < q) :
    Nonempty (E.originalScalarCompactModule h l pair size odd ι ψ (2*f+q) ≅
      E.reducedScalarCompactModule h l pair size odd ι ψ q) := by
  let : Nontrivial (chartRing (chartAppendEquations D (List.ofFn (E.freeCoefficientPolynomial h l)))) :=
    inferInstanceAs (Nontrivial (chartRing (Z)))
  let : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  let residual := fourierIntegralLevelDiagram (k := k) (chartMap (Z) (P))
  have ann (s : ℕᵒᵖ) : ∃ power : ℕ, 2^power • 𝟙 (residual.obj s) = 0 :=
    ⟨s.unop,fourierIntegralLevelDiagram_annihilator (k := k) (chartMap (Z) (P)) s.unop⟩
  let iso := compactTower_compareCuts (originalTree) (reducedTree)
    residual u i V.j V.p out d dim ann agree q high
  let e := (E.originalScalarCompact_restrictedResidual h l pair size D den eqs pt C odd ι ψ nt q V).some
  exact ⟨e ≪≫ (ModuleCat.extendScalars _).mapIso (lim.mapIso iso) ≪≫
    (E.reducedScalarCompact_onIncidenceTree h l pair size D den eqs V odd ι ψ q).some.symm⟩

end DimensionGrowth.Endpoint
