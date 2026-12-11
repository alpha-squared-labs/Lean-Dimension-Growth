/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLinePolarMaskOrbit
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointPlaneOrbitOpen

/-! The complement of all conjugate polar planes is a descended
endpoint open in the original coordinates. All its tests factor through
the four normal coordinates even for a non-rational free plane. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The constant bounding the complexity of the endpoint open is chosen
before the field or the geometric frame. The original deleted set is a
union of at most 3·2ⁿ conjugate linear spaces of codimension two. -/
theorem singleLine_conjugateEndpoint (n f : ℕ) : ∃ b : ℕ,∀ (k : Type) [Field k] [NeZero (2:Alg k)]
    (F : Poly k n) (M : NormalForms (Alg k) 4 f) (e : Vec (Alg k) n ≃ₗ[Alg k] Vec (Alg k) f × Vec (Alg k) 4),
    F.IsHomogeneous 3 → 1≤f → (∀ x,eval x (geometric F)=dot (e x).1 (M.mapValue (e x).2)+eval (e x).2 M.residual) →
    singleLine M.base → M.genericallyFinite → (∀ y≠0,affineDim (M.fiber y)≤1) →
    ∃ A : Endpoint k n f 4,A.F=F ∧ A.frame=e ∧ A.H=M.outputs ∧ A.G=M.residual ∧ complexity A.openSet b ∧
      complexity A.normalOpen (4+b) ∧ (∀ u∈A.normalOpen,M.mapValue u≠0) ∧ codimAtLeast A.openSetᶜ 2 ∧
      complexity A.openSetᶜ (n+(3*2^n)*(n+(n+1)+1)) ∧
      ∃ planes : Finset (Submodule (Alg k) (Vec (Alg k) n)),planes.card≤3*2^n ∧
        (∀ x,x∈A.openSetᶜ ↔ ∃ W∈planes,x∈W) ∧ ∀ W∈planes,finrank (Alg k) W+2=n ∧ singularCone (geometric F)⊆(W:Set _) := by
  obtain ⟨b,build⟩ := endpointOfPlaneOrbit n f
  refine ⟨b,?_⟩
  intro k _ _ F M e hom hf val line finite small
  obtain ⟨P,base,planes,card,orbit,props⟩ := singleLine_polarMaskOrbit F hom M hf e.toLinearMap e.surjective val line finite small
  obtain ⟨A,hF,he,hH,hG,mask,normal,out,codim,complex,union⟩ :=
    build k F M e val P planes card orbit (fun W hW ↦ ⟨(props W hW).1,(props W hW).2.1⟩)
  refine ⟨A,hF,he,hH,hG,mask,normal,?_,codim,complex,planes,card,union,
    fun W hW ↦ ⟨(props W hW).1,(props W hW).2.2⟩⟩
  intro u hu zero
  apply out u hu
  apply (base _).mpr
  change M.mapValue (e (e.symm (0,u))).2=0
  rwa [e.apply_symm_apply]

end DimensionGrowth
