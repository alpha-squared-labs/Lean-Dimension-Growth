/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenGeometricRank
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricCompactRanks

/-! The two geometric rank modules in `Claim.nonsplitOrthogonality`, computed on independent
compactifications of the endpoint open and residual incidence. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Endpoint
open EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
    (h l : Vec k n) (pair : Bool) (size : ∃ b, complexity E.openSet b)
local notation "Ω" => Alg k
local notation "S₁" => E.originalScalarDomain h pair
local notation "S₂" => (E.reduced h l pair).domain 0
local notation "P₁" => geometric (E.originalScalarPolynomial h l)
local notation "P₂" => E.scalarSlicePolynomial h l 0
local notation "model₁" pt:arg => polynomialConstructibleModel (S₁) (P₁) (E.scalarDomain_constructible h pair size) pt
local notation "model₂" pt:arg => polynomialConstructibleModel (S₂) (P₂) (E.reducedDomain_constructible h l pair size) pt

/-- Empty original support gives the full module shift without a base-change
or an open-mask assumption. The incidence support is then also empty. -/
theorem scalarCompactModuleShift_empty (empty : ¬ (S₁).Nonempty)
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    Nonempty (E.originalScalarCompactModule h l pair size odd ι ψ (2*f+d) ≅
      E.reducedScalarCompactModule h l pair size odd ι ψ d) := by
  classical
  have rempty : ¬ (S₂).Nonempty := fun ⟨z,hz⟩ ↦ empty ⟨E.scalarLift 0 z,
    ((E.reduced_domain_coefficient h l pair z).mp hz).1⟩
  simp only [originalScalarCompactModule,reducedScalarCompactModule,geometricPolynomialCompactModule,
    dite_eq_right empty,dite_eq_right rempty]
  exact ⟨Iso.refl _⟩

/-- For an open endpoint mask, any compactification of the same open computes the module defining
its geometric rank. This includes dimension zero and one. -/
theorem originalScalarCompactModule_onOpen (mask : algebraicSet E.openSetᶜ)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0}) (pt : (S₁).Nonempty) :
    let M := model₁ pt
    ∀ (C : TauCeti.Compactification (M.interiorOpen.ι ≫ Spec.algebraMap Ω (fourierComponentRing (S₁))))
      (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ),
      Nonempty (E.originalScalarCompactModule h l pair size odd ι ψ d ≅ M.openModelCompactModule C ι ψ d) := by
  obtain ⟨X,Y,hX,hY,eq⟩ := E.originalScalarDomain_algebraicDifference h pair mask
  exact geometricPolynomialCompactModule_onOpenModel (P₁) _ pt hX hY eq curves

/-- The residual incidence rank has the same open coefficient construction
on any independent compactification of the residual domain. -/
theorem reducedScalarCompactModule_onOpen (mask : algebraicSet E.openSetᶜ)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0}) (pt : (S₂).Nonempty) :
    let M := model₂ pt
    ∀ (C : TauCeti.Compactification (M.interiorOpen.ι ≫ Spec.algebraMap Ω (fourierComponentRing (S₂))))
      (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ),
      Nonempty (E.reducedScalarCompactModule h l pair size odd ι ψ d ≅ M.openModelCompactModule C ι ψ d) := by
  obtain ⟨X,Y,hX,hY,eq⟩ := E.reducedScalarDomain_algebraicDifference h l pair mask
  exact geometricPolynomialCompactModule_onOpenModel (P₂) _ pt hX hY eq curves

end DimensionGrowth.Endpoint
