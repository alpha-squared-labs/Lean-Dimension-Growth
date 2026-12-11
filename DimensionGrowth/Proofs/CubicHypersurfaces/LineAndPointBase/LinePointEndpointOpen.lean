/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointPolarOrbit
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointPlaneOrbitOpen

/-! The endpoint of the count with a base line and isolated points on the original field, obtained
by deleting the orbit of the inverse image of the distinguished base line. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.LinePoint

/-- The original and normal opens are uniformly constructible. Their tests
remove the conjugate planes above the marked line; isolated base directions
are allowed on the retained normal open. -/
theorem conjugateEndpoint (n f : ℕ) : ∃ b : ℕ,∀ (k : Type) [Field k] [NeZero (2:Alg k)]
    (F : Poly k n) (M : NormalForms (Alg k) 4 f)
    (e : Vec (Alg k) n ≃ₗ[Alg k] Vec (Alg k) f × Vec (Alg k) 4)
    (U : Submodule (Alg k) (Vec (Alg k) 4)),
    1≤f → singularCodim F 3 →
    (∀ x,eval x (geometric F)=dot (e x).1 (M.mapValue (e x).2)+eval (e x).2 M.residual) →
    finrank (Alg k) U=2 → linearPoints U⊆M.base → (M.base \ linearPoints U).Finite →
    ∃ A : Endpoint k n f 4,A.F=F ∧ A.frame=e ∧ A.H=M.outputs ∧ A.G=M.residual ∧ complexity A.openSet b ∧
      complexity A.normalOpen (4+b) ∧ (∀ u∈A.normalOpen,u∉U) ∧ codimAtLeast A.openSetᶜ 2 ∧
      complexity A.openSetᶜ (n+(3*2^n)*(n+(n+1)+1)) ∧
      ∃ planes : Finset (Submodule (Alg k) (Vec (Alg k) n)),planes.card≤3*2^n ∧
        (∀ x,x∈A.openSetᶜ ↔ ∃ W∈planes,x∈W) ∧ ∀ W∈planes,finrank (Alg k) W+2=n := by
  obtain ⟨b,build⟩ := endpointOfPlaneOrbit n f
  refine ⟨b,?_⟩
  intro k _ _ F M e U hf cod val two line fin
  let E : Endpoint k n f 4 := ⟨F,Set.univ,Set.univ,e,M.outputs,M.quadratic,M.residual,M.cubic,
    fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,val⟩
  let P := U.comap (endpointNormalProjection E)
  obtain ⟨planes,card,orbit,props⟩ := polarOrbit E M.independent hf cod U two line fin
  obtain ⟨A,hF,he,hH,hG,mask,normal,out,codim,complex,union⟩ := build k F M e val P planes card orbit props
  refine ⟨A,hF,he,hH,hG,mask,normal,?_,codim,complex,planes,card,union,fun W hW ↦ (props W hW).1⟩
  intro u hu mem
  apply out u hu
  change (e (e.symm (0,u))).2∈U
  rwa [e.apply_symm_apply]

end DimensionGrowth.LinePoint
