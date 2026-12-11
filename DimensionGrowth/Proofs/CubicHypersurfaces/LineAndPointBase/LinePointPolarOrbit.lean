/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointPolarPlanes
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointComponentPlaneOrbit
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointCubicZeroBlock
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSkewLineModel
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLinePolarMaskOrbit
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent

/-! The conjugates of the `Claim.lineAndIsolatedPoints` base-line preimage form a bounded orbit.
Each contains the original coefficient space, including at primes where
the chosen normal frame only exists geometrically. -/
public noncomputable section
open Module MvPolynomial Submodule
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] [NeZero (2:Alg k)] {n f : ℕ}
local notation "Ω" => Alg k

/-- For the codimension-three `Claim.lineAndIsolatedPoints` cubic over its original field, the
orbit of the deletion plane has at most 3·2ⁿ elements. -/
theorem polarOrbit (E : Endpoint k n f 4) (ind : LinearIndependent Ω E.H)
    (positive : 1≤f) (cod : singularCodim E.F 3) (U : Submodule Ω (Vec Ω 4))
    (two : finrank Ω U=2) (line : linearPoints U⊆(endpointNormalForms E ind).base)
    (fin : ((endpointNormalForms E ind).base \ linearPoints U).Finite) :
    let P := U.comap (endpointNormalProjection E)
    ∃ planes : Finset (Submodule Ω (Vec Ω n)),planes.card≤3*2^n ∧
      (∀ W,W∈planes ↔ ∃ σ : Ω ≃ₐ[k] Ω, geometricPlaneAction n σ P=W) ∧
      ∀ W∈planes,finrank Ω W+2=n ∧ geometricEndpointFreePlane E≤W := by
  intro P
  let N := endpointNormalProjection E
  let S := geometricEndpointFreePlane E
  let A (σ : Ω ≃ₐ[k] Ω) := geometricPlaneAction n σ S
  let B (σ : Ω ≃ₐ[k] Ω) := geometricPlaneAction n σ P
  have ambient : n=f+4 := by simpa only [finrank_prod,finrank_fin_fun] using E.frame.finrank_eq
  have onto : Function.Surjective N := fun x ↦ ⟨E.frame.symm (0,x),congrArg Prod.snd (E.frame.apply_symm_apply _)⟩
  have rankS : finrank Ω S=f := endpointFramePlane_finrank E.frame
  have rankP : finrank Ω P+2=n := by
    have r := quotientComap_finrank N onto U
    change finrank Ω U+finrank Ω S=finrank Ω P at r
    omega
  have fixed (σ : Ω ≃ₐ[k] Ω) (acts : A σ=S) : B σ=P := by
    apply uniquePolarPlane E ind U two fin _ ((congrArg (·+2) (geometricPlaneAction_finrank σ P)).trans rankP)
    rintro _ ⟨v,hv,rfl⟩ h hh
    obtain ⟨h₀,hh₀,rfl⟩ := (show h∈A σ from acts ▸ hh)
    have root : (endpointNormalForms E ind).mapValue (N v)=0 := quaternaryBaseLine_values (endpointNormalForms E ind) U line _ hv
    have van := (freePolar_zero_iff (endpointNormalForms E ind) E.frame.toLinearMap E.frame.surjective E.eqn v).mp root h₀ hh₀
    exact (conjugatePolar_eval σ E.F h₀ v).trans ((congrArg σ van).trans σ.map_zero)
  exact endpointComponentPlaneOrbit E ind positive cod P 2 rankP fixed fun σ ↦
    Submodule.map_le_iff_le_comap.mp (conjugateFreeProjects E ind U two line fin σ)

end DimensionGrowth.LinePoint
