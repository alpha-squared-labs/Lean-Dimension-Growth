/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointConjugateNormalRank
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointGaloisHull
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointCubicZeroBlock
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSingular
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSkewLineModel
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.CubicSingularComponentBound
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent

/-! A marked linear deletion attached intrinsically to a maximal singular
coefficient space has at most as many conjugates as the free space. -/
public noncomputable section
open Module MvPolynomial Submodule
namespace DimensionGrowth
variable {k : Type} [Field k] {n f : ℕ}
local notation "Ω" => Alg k

private theorem inverseAction (σ : Ω ≃ₐ[k] Ω) (V : Submodule Ω (Vec Ω n)) :
    geometricPlaneAction n σ.symm (geometricPlaneAction n σ V)=V := by
  apply SetLike.coe_injective
  rw [endpointAction_image,endpointAction_image,Set.image_image]
  have inv : extendVec (n:=n) σ.symm.toRingHom ∘ extendVec σ.toRingHom=id :=
    funext fun x ↦ funext fun i ↦ σ.symm_apply_apply (x i)
  change (extendVec (n:=n) σ.symm.toRingHom ∘ extendVec σ.toRingHom) '' (V:Set _)=(V:Set _)
  rw [inv,Set.image_id]

/-- A bound for the full orbit of a marked plane, including primes where
the coefficient space and the plane are defined only geometrically. -/
theorem endpointComponentPlaneOrbit (E : Endpoint k n f 4) (ind : LinearIndependent Ω E.H)
    (positive : 1≤f) (cod : singularCodim E.F 3) (P : Submodule Ω (Vec Ω n)) (c : ℕ)
    (rankP : finrank Ω P+c=n)
    (fixed : ∀ σ : Ω ≃ₐ[k] Ω,geometricPlaneAction n σ (geometricEndpointFreePlane E)=geometricEndpointFreePlane E →
      geometricPlaneAction n σ P=P)
    (projects : ∀ σ : Ω ≃ₐ[k] Ω,geometricPlaneAction n σ (geometricEndpointFreePlane E)≤P) :
    ∃ planes : Finset (Submodule Ω (Vec Ω n)),planes.card≤3*2^n ∧
      (∀ W,W∈planes ↔ ∃ σ : Ω ≃ₐ[k] Ω, geometricPlaneAction n σ P=W) ∧
      ∀ W∈planes,finrank Ω W+c=n ∧ geometricEndpointFreePlane E≤W := by
  classical
  let M := endpointNormalForms E ind
  let S := geometricEndpointFreePlane E
  let A (σ : Ω ≃ₐ[k] Ω) := geometricPlaneAction n σ S
  let B (σ : Ω ≃ₐ[k] Ω) := geometricPlaneAction n σ P
  have ambient : n=f+4 := by simpa only [finrank_prod,finrank_fin_fun] using E.frame.finrank_eq
  have rankS : finrank Ω S=f := endpointFramePlane_finrank E.frame
  obtain ⟨d,dim,eq⟩ := cod
  have df : d=f := by omega
  subst d
  have component : maxSingularComponent (geometric E.F) (S : Set _) :=
    ⟨⟨subspace_zeroLocus S,fun a x hx ↦ S.smul_mem a hx⟩,
      (subspaceIdeal_dimension S (d:=f-1) (by omega)).1.2.1,
      (fun x hx ↦ M.singular_of_normalZero E.frame.toLinearMap E.eqn x hx),
      (subspace_affineDim S).trans ((congrArg (fun r : ℕ ↦ (r : WithBot ℕ∞)) rankS).trans dim.symm)⟩
  obtain ⟨finite,cap⟩ := cubic_maxSingularComponents_card (endpoint_geometricHomogeneous E) (by omega) dim positive
  have determines {σ τ : Ω ≃ₐ[k] Ω} (same : A τ=A σ) : B τ=B σ := by
    have stabilizes : A (τ.trans σ.symm)=S := by
      change geometricPlaneAction n (τ.trans σ.symm) S=S
      rw [←endpointAction_comp,show geometricPlaneAction n τ S=A σ from same]
      exact inverseAction σ S
    apply (geometricPlaneAction n σ.symm).injective
    change geometricPlaneAction n σ.symm (geometricPlaneAction n τ P)=geometricPlaneAction n σ.symm (geometricPlaneAction n σ P)
    rw [inverseAction,endpointAction_comp]
    exact fixed _ stabilizes
  let T := Set.range A
  have maps : Set.MapsTo (fun V : Submodule Ω (Vec Ω n) ↦ (V:Set _)) T {C | maxSingularComponent (geometric E.F) C} := by
    rintro _ ⟨σ,rfl⟩
    exact maxSingularComponent_conjugate σ E.F component
  have tf : T.Finite := finite.of_injOn maps SetLike.coe_injective.injOn
  have tc := (Set.ncard_le_ncard_of_injOn _ maps SetLike.coe_injective.injOn finite).trans cap
  choose pick chosen using fun V : T ↦ V.property
  let planes := tf.toFinset.attach.image fun V ↦ B (pick ⟨V.val,tf.mem_toFinset.mp V.property⟩)
  have orbit (W) : W∈planes ↔ ∃ σ,B σ=W := by
    constructor
    · intro hw
      obtain ⟨_,_,eq⟩ := Finset.mem_image.mp hw
      exact ⟨_,eq⟩
    · rintro ⟨σ,rfl⟩
      let V : T := ⟨A σ,⟨σ,rfl⟩⟩
      let v : tf.toFinset := ⟨V,tf.mem_toFinset.mpr V.property⟩
      exact Finset.mem_image.mpr ⟨v,Finset.mem_attach _ _,determines (chosen V)⟩
  refine ⟨planes,Finset.card_image_le.trans ?_,orbit,?_⟩
  · simpa only [Finset.card_attach,←Set.ncard_eq_toFinset_card T tf] using tc
  intro W hw
  obtain ⟨σ,rfl⟩ := (orbit W).mp hw
  have inside : A σ.symm≤P := projects σ.symm
  have inc := (geometricPlaneAction n σ).monotone inside
  change geometricPlaneAction n σ (geometricPlaneAction n σ.symm S)≤B σ at inc
  rw [show geometricPlaneAction n σ (geometricPlaneAction n σ.symm S)=S from inverseAction σ.symm S] at inc
  exact ⟨(congrArg (·+c) (geometricPlaneAction_finrank σ P)).trans rankP,inc⟩

end DimensionGrowth
