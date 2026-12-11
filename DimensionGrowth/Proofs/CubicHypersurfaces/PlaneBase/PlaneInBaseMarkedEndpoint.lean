/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseGeometricSingle
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.QuotientAdmissibleOpen
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows

/-! The eight-variable residue endpoint and its open are obtained from
the original `Claim.planeInBase` equation, including in the presence of a vertex. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The mark works for both endpoints and is intrinsic to the eight-variable cubic. -/
theorem planeBase_markedEndpoint {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:Alg k)] (F : Poly k 8)
    (hom : F.IsHomogeneous 3) (shape : geomNormal F 4 4 fun M ↦ containsPlane M.base) :
    ∃ (H : Submodule k (Vec k 8)) (E : Endpoint k 8 4 4) (y : Module.Dual (Alg k) (Vec (Alg k) 4))
      (e : Vec (Alg k) 4 ≃ₗ[Alg k] Vec (Alg k) 4), finrank k H=7 ∧ E.F=F ∧
      (∀ x, (fun i ↦ eval x (E.H i))=y x • e x) ∧ E.normalOpen={x | y x≠0} ∧
      E.openSet=(baseSpace H : Set (Vec (Alg k) 8))ᶜ ∧ complexity E.openSet 14 ∧
      (∀ z,z∈baseSpace H ↔ (hessian (geometric F) z).rank≤5) ∧
      ∀ z,z∉baseSpace H → (hessian (geometric F) z).rank=8 := by
  obtain ⟨H,rk,low,high,which⟩ := planeBase_groundHyperplane F hom shape
  obtain ⟨M,⟨L,onto,form⟩,plane⟩ := shape
  obtain ⟨y,e,ny,values⟩ := (quaternaryPlaneBase_fullSystem M).mp plane
  have dim : finrank (Alg k) (Vec (Alg k) 8)=finrank (Alg k) (Vec (Alg k) 4 × Vec (Alg k) 4) := by simp [finrank_prod]
  let R := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr onto,onto⟩
  have mem := which M L onto form y e ny values
  let O := {z : Vec (Alg k) 4 | y z≠0}
  have stable (σ : Alg k ≃ₐ[k] Alg k) (z : Vec (Alg k) 8) (hz : z∈baseSpace H) : extendVec σ.toRingHom z∈baseSpace H :=
    geometricPlaneAction_baseSpace σ H ▸
      (show extendVec σ.toRingHom z∈geometricPlaneAction 8 σ (baseSpace H) from ⟨z,hz,rfl⟩)
  let E : Endpoint k 8 4 4 := ⟨F,(baseSpace H : Set _)ᶜ,O,R,M.outputs,M.quadratic,M.residual,M.cubic,
    fun z ↦ not_congr (mem z),fun σ z ↦ not_congr ⟨fun hz ↦ by
      have prev := stable σ.symm _ hz
      rwa [show extendVec σ.symm.toRingHom (extendVec σ.toRingHom z)=z from funext fun i ↦ σ.symm_apply_apply _] at prev,
      stable σ z⟩,form⟩
  let chart : Chart (Alg k) 4 := ⟨[],[functionalPolynomial y]⟩
  have carrier : O=chart.carrier := by ext z;simp [O,chart,Chart.carrier,eval_functionalPolynomial]
  have small : complexity O 6 := carrier ▸ Chart.complexity_carrier (b:=1)
    (by simpa [chart,Chart.bounded] using (functionalPolynomial_hom y).totalDegree_le)
  let N := (LinearMap.snd (Alg k) (Vec (Alg k) 4) (Vec (Alg k) 4)).comp L
  have pre : E.openSet=N ⁻¹' O := Set.ext fun z ↦ E.open_eq z
  exact ⟨H,E,y,e,by omega,rfl,values,rfl,rfl,pre ▸ complexity_linearPullback N small,low,high⟩

/-- After removing the original vertex, the same rank-eight open is pulled
back to every original spatial coordinate and displacement. -/
structure PlaneBaseEndpointData {k : Type} [Field k] {n : ℕ} (F : Poly k n) where
  quotient : Vec k n →ₗ[k] Vec k 8
  endpoint : Endpoint k 8 4 4
  factor : Module.Dual (Alg k) (Vec (Alg k) 4)
  outputFrame : Vec (Alg k) 4 ≃ₗ[Alg k] Vec (Alg k) 4
  hyperplane : Submodule k (Vec k n)
  onto : Function.Surjective quotient
  effective_eq : effective F=8
  equation : F=linearPullback quotient endpoint.F
  outputs : ∀ x, (fun i ↦ eval x (endpoint.H i))=factor x • outputFrame x
  normalOpen : endpoint.normalOpen={x | factor x≠0}
  complexity_open : complexity endpoint.openSet 14
  dimension : finrank k hyperplane+1=n
  admissible : admissibleOpen (baseSpace hyperplane) (baseSpace hyperplane : Set (Vec (Alg k) n))ᶜ (n+14)
  marked : ∀ z,z∈hyperplane ↔ (hessian F z).rank≤5
  outside : ∀ z,z∉hyperplane → (hessian F z).rank=8
  originalOpen : ∀ z,geomGrid endpoint.openSet (quotient z) ↔ (hessian F z).rank=8

theorem planeBase_originalEndpoint {k : Type} [Field k] [Fintype k] {n : ℕ}
    (F : Poly k n) (char : 3<ringChar k) (geo : geoForm 3 F) (shape : geomNormal F 4 4 fun M ↦ containsPlane M.base) :
    Nonempty (PlaneBaseEndpointData F) := by
  obtain ⟨eff,G,L,sur,eq,geoG,std⟩ := planeBase_residueQuotient F char geo shape
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero (by omega : ringChar k≠2))⟩
  obtain ⟨H,E,y,e,rk,ef,values,O,openSet,size,low,high⟩ := planeBase_markedEndpoint G geoG.1 std
  let D := H.comap L
  let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  have total := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at total
  have dimension : finrank k D+1=n := by have := quotientComap_finrank L sur H;change finrank k (H.comap L)+1=n;omega
  have seteq : P ⁻¹' E.openSet=(baseSpace D : Set (Vec (Alg k) n))ᶜ := by
    rw [openSet,show baseSpace D=(baseSpace H).comap P from baseSpace_quotientComap L sur H];rfl
  have one : admissibleOpen (baseSpace H) E.openSet 14 := by
    refine ⟨size,[baseSpace H],by simp,by simp,?_,?_,E.descent⟩
    · intro U mem
      rw [List.mem_singleton] at mem
      subst U
      rw [baseSpace_finrank,rk]
    · rw [openSet];ext;simp
  have adm := admissibleOpen_quotientPreimage L one (geometricQuotient_surjective L sur)
  change admissibleOpen ((baseSpace H).comap P) (P ⁻¹' E.openSet) (n+14) at adm
  rw [seteq,←baseSpace_quotientComap L sur H] at adm
  let η := algebraMap k (Alg k)
  have rank (z) : (hessian (geometric G) (extendVec η (L z))).rank=(hessian F z).rank := by
    rw [geometric,mappedHessian,mappedMatrix_rank,eq,cubicHessian_rank_surjectivePullback _ sur geoG.1]
  have member (z) : extendVec η (L z)∈baseSpace H ↔ z∈D := by
    change L z∈planeFieldPoints k (baseSpace H) ↔ L z∈H
    have same : planeFieldPoints k (baseSpace H)=H := planeFieldPoints_extension (L:=Alg k) H
    rw [same]
  refine ⟨⟨L,E,y,e,D,sur,eff,ef ▸ eq,values,O,size,dimension,adm,fun z ↦ ?_,fun z hz ↦ ?_,fun z ↦ ?_⟩⟩
  · rw [←member,low,rank]
  · exact (rank z).symm.trans (high _ (fun mem ↦ hz ((member z).mp mem)))
  · change extendVec η (L z)∈E.openSet ↔ _
    rw [openSet,Set.mem_compl_iff]
    refine ⟨fun m ↦ (rank z).symm.trans (high _ m),fun hi h ↦ ?_⟩
    have b := (low _).mp h
    rw [rank,hi] at b
    omega

end DimensionGrowth
