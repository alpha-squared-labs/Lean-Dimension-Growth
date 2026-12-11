/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourMaskDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The endpoint of `Claim.exceptionalFourOutputModel` in the ground field's eight effective variables. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.ExceptionalFour

/-- The hyperplane defining the endpoint open descends for every
geometric presentation. Both the normal open and its inverse image have
complexity bounds independent of the coefficients and of the field. -/
theorem groundEndpoint {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:Alg k)]
    (F : Poly k 8) (hom : F.IsHomogeneous 3) (model : exceptionalFour (geometric F)) :
    ∃ (H : Submodule k (Vec k 8)) (A : Endpoint k 8 4 4),finrank k H=7 ∧
      A.F=F ∧ A.H=forms (Alg k) ∧ A.openSet=(baseSpace H : Set (Vec (Alg k) 8))ᶜ ∧
      A.normalOpen={u | u 1≠0} ∧ complexity A.normalOpen 6 ∧ complexity A.openSet 14 := by
  let E := Alg k
  obtain ⟨G,hg,L,sur,values⟩ := (presentation_iff _).mp model
  have dim : finrank E (Vec E 8)=finrank E (Vec E 4 × Vec E 4) := by simp [finrank_prod]
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr sur,sur⟩
  have form (z) : eval z (geometric F)=dot (e z).1 (output (e z).2)+eval (e z).2 G := by
    change eval z (geometric F)=dot (L z).1 (output (L z).2)+eval (L z).2 G
    rw [←normal_value G hg]
    exact values z
  obtain ⟨H,rk,mem⟩ := endpointHyperplane_descends F hom G hg e form
  let O : Set (Vec E 4) := {u | u 1≠0}
  let N := (LinearMap.snd E (Vec E 4) (Vec E 4)).comp e.toLinearMap
  have stable (σ : E ≃ₐ[k] E) (z : Vec E 8) (hz : z∈baseSpace H) : extendVec σ.toRingHom z∈baseSpace H :=
    geometricPlaneAction_baseSpace σ H ▸
      (show extendVec σ.toRingHom z∈geometricPlaneAction 8 σ (baseSpace H) from ⟨z,hz,rfl⟩)
  let A : Endpoint k 8 4 4 := ⟨F,(baseSpace H : Set (Vec E 8))ᶜ,O,e,forms E,(normal G hg).quadratic,G,hg,
    fun z ↦ not_congr (mem z),fun σ z ↦ not_congr ⟨fun hz ↦ by
      have prev := stable σ.symm _ hz
      rwa [show extendVec σ.symm.toRingHom (extendVec σ.toRingHom z)=z from funext fun i ↦ σ.symm_apply_apply _] at prev,
      stable σ z⟩,fun z ↦ by
      rw [show (fun i ↦ eval (e z).2 (forms E i))=output (e z).2 from funext (eval_forms _)]
      exact form z⟩
  let chart : Chart E 4 := ⟨[],[X 1]⟩
  have carrier : O=chart.carrier := by ext z; simp [O,chart,Chart.carrier]
  have small : complexity O 6 := carrier ▸ Chart.complexity_carrier (b:=1) (by simp [chart,Chart.bounded])
  have pre : A.openSet=N ⁻¹' O := Set.ext fun z ↦ A.open_eq z
  exact ⟨H,A,rk,rfl,rfl,rfl,rfl,small,pre ▸ complexity_linearPullback N small⟩

end DimensionGrowth.ExceptionalFour
