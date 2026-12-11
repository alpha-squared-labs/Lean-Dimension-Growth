/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveResidueModel
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveOppositeRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveHyperplane
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianWitness
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry

/-! The Hessian detects the marked hyperplane without requiring the
geometric free five-space, or the components of the conic, to descend. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:Alg k)]

/-- In the geometric nine-variable frame the marked hyperplane is precisely
the rank-at-most-six Hessian locus. Its complement has rank at least eight.
The hyperplane therefore descends to the field of the cubic. -/
theorem planeConicFive_markedHyperplane (F : Poly k 9) (hom : F.IsHomogeneous 3)
    (M : NormalForms (Alg k) 4 5) (A : Mat (Alg k) 3) (sym : A.IsSymm)
    (out : ∀ z,M.mapValue z=planeConicFiveValues A z)
    (e : Vec (Alg k) 9 ≃ₗ[Alg k] (Vec (Alg k) 5 × Vec (Alg k) 4))
    (form : ∀ z,eval z (geometric F)=dot (e z).1 (M.mapValue (e z).2)+eval (e z).2 M.residual) :
    ∃ H : Submodule k (Vec k 9),finrank k H=8 ∧ (∀ z,z∈baseSpace H ↔ (e z).2 0=0) ∧
      (∀ z,z∈baseSpace H ↔ (hessian (geometric F) z).rank≤6) ∧
      ∀ z,z∉baseSpace H → 8≤(hessian (geometric F) z).rank := by
  have homF : (geometric F).IsHomogeneous 3 := hom.map _
  obtain ⟨W,dim,cut,low⟩ := planeConicFive_lowOnPlane (geometric F) homF A M.residual e.toLinearMap
    e.surjective (fun z ↦ by simpa only [out,LinearEquiv.coe_toLinearMap] using form z)
  have high (z) (hz : z∉W) : 8≤(hessian (geometric F) z).rank := by
    have live : (e z).2 0≠0 := fun eq ↦ hz ((cut z).mpr eq)
    have cross := normalModel_displacementCrossRank M (geometric F) homF e form z
    rwa [planeConicFive_jacobian_offPlane M A sym out _ live] at cross
  have fixed (σ : Alg k ≃ₐ[k] Alg k) : geometricPlaneAction 9 σ W=W := by
    apply Submodule.eq_of_le_of_finrank_eq _ (geometricPlaneAction_finrank σ _)
    rintro _ ⟨x,hx,rfl⟩
    by_contra off
    have big : 8≤(hessian (geometric F) (extendVec σ.toRingHom x)).rank := high _ off
    have back := hessianRank_extendPoint σ.symm.toRingHom (geometric F) (extendVec σ.toRingHom x)
    have fm : MvPolynomial.map σ.symm.toRingHom (geometric F)=geometric F := by
      rw [geometric,MvPolynomial.map_map,show σ.symm.toRingHom.comp (algebraMap k (Alg k))=algebraMap k (Alg k) from RingHom.ext σ.symm.commutes]
    have vec : extendVec σ.symm.toRingHom (extendVec σ.toRingHom x)=x := funext fun i ↦ σ.symm_apply_apply (x i)
    rw [fm,vec] at back
    have small := low x hx
    omega
  let H := planeFieldPoints k W
  have desc : baseSpace H=W := baseSpace_of_galoisStable W (fun σ ↦ congrArg SetLike.coe (fixed σ))
  refine ⟨H,?_,desc ▸ cut,?_,desc ▸ high⟩
  · rw [←baseSpace_finrank H,desc];omega
  · intro z
    rw [desc]
    exact ⟨low z,fun small ↦ Classical.byContradiction (fun off ↦ by have := high z off;omega)⟩

/-- The actual endpoint in the nine-variable quotient with its unique
ground-field hyperplane. This applies to every conic rank, in characteristic
zero and over finite fields of odd characteristic. -/
theorem planeConicFive_markedEndpoint {r : ℕ} (F : Poly k 9) (hom : F.IsHomogeneous 3)
    (std : geomNormal F 4 5 (fun M ↦ ∃ A : Mat (Alg k) 3,A.IsSymm ∧ r≤A.rank ∧
      ∀ z,M.mapValue z=planeConicFiveValues A z)) :
    ∃ (H : Submodule k (Vec k 9)) (E : Endpoint k 9 5 4) (A : Mat (Alg k) 3),
      A.IsSymm ∧ r≤A.rank ∧ finrank k H=8 ∧ E.F=F ∧
      (∀ z,(fun i ↦ eval z (E.H i))=planeConicFiveValues A z) ∧
      E.normalOpen={u | u 0≠0} ∧ E.openSet=(baseSpace H : Set (Vec (Alg k) 9))ᶜ ∧
      complexity E.normalOpen 6 ∧ complexity E.openSet 15 := by
  obtain ⟨M,⟨L,onto,form⟩,A,sym,rank,out⟩ := std
  have dim : finrank (Alg k) (Vec (Alg k) 9)=finrank (Alg k) (Vec (Alg k) 5 × Vec (Alg k) 4) := by simp [finrank_prod]
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr onto,onto⟩
  obtain ⟨H,rk,mem,_,_⟩ := planeConicFive_markedHyperplane F hom M A sym out e form
  let O : Set (Vec (Alg k) 4) := {u | u 0≠0}
  let N := (LinearMap.snd (Alg k) (Vec (Alg k) 5) (Vec (Alg k) 4)).comp e.toLinearMap
  have stable (σ : Alg k ≃ₐ[k] Alg k) (z : Vec (Alg k) 9) (hz : z∈baseSpace H) : extendVec σ.toRingHom z∈baseSpace H :=
    geometricPlaneAction_baseSpace σ H ▸
      (show extendVec σ.toRingHom z∈geometricPlaneAction 9 σ (baseSpace H) from ⟨z,hz,rfl⟩)
  let E : Endpoint k 9 5 4 := ⟨F,(baseSpace H : Set _)ᶜ,O,e,M.outputs,M.quadratic,M.residual,M.cubic,
    fun z ↦ not_congr (mem z),fun σ z ↦ not_congr ⟨fun hz ↦ by
      have prev := stable σ.symm _ hz
      rwa [show extendVec σ.symm.toRingHom (extendVec σ.toRingHom z)=z from funext fun i ↦ σ.symm_apply_apply _] at prev,
      stable σ z⟩,form⟩
  let chart : Chart (Alg k) 4 := ⟨[],[X 0]⟩
  have carrier : O=chart.carrier := by ext z;simp [O,chart,Chart.carrier]
  have small : complexity O 6 := carrier ▸ Chart.complexity_carrier (b:=1) (by simp [chart,Chart.bounded])
  have pre : E.openSet=N ⁻¹' O := Set.ext fun z ↦ E.open_eq z
  exact ⟨H,E,A,sym,rank,rk,rfl,out,rfl,rfl,small,pre ▸ complexity_linearPullback N small⟩

end DimensionGrowth
