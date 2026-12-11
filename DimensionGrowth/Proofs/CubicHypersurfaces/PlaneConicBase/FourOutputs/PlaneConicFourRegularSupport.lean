/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourRegularCentre
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import TauCeti.Algebra.MvPolynomial.Degrees

/-! The exceptional cone test in the original displacement and Fourier
coordinates. The dimension-three incidence of the generically finite
models has joint codimension three before the twist frequencies. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.PlaneConicFour
variable {K : Type} [Field K]

private theorem outputPreimage_complexity (M : NormalForms K 4 4) {b : ℕ}
    (C : Set (Vec K 4)) (cx : complexity C b) :
    complexity (M.mapValue ⁻¹' C) (2*b) := by
  let pick (D : Chart K 4) : Chart K 4 :=
    ⟨D.equations.map (aeval M.outputs),D.inequations.map (aeval M.outputs)⟩
  have read (x : Vec K 4) (F : Poly K 4) : eval x (aeval M.outputs F)=eval (M.mapValue x) F := by
    change aeval (R:=K) x (aeval M.outputs F)=_
    rw [comp_aeval_apply,aeval_eq_eval]
    rfl
  obtain ⟨n,parts,len,bound,sets⟩ := cx
  refine ⟨by omega,parts.map pick,by rw [List.length_map];omega,?_,?_⟩
  · intro D hd
    obtain ⟨D,mem,rfl⟩ := List.mem_map.mp hd
    obtain ⟨size,degree⟩ := bound D mem
    refine ⟨by simpa only [pick,List.length_map] using size.trans (show b≤2*b by omega),?_⟩
    intro F hf
    rw [show (pick D).equations++(pick D).inequations=(D.equations++D.inequations).map (aeval M.outputs)
      from (List.map_append ..).symm] at hf
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hf
    exact (totalDegree_aeval_le (D:=2) G (fun i _ ↦ (M.quadratic i).totalDegree_le)).trans
      (by simpa only [mul_comm 2] using Nat.mul_le_mul_left 2 (degree G hG))
  · rw [sets]
    ext x
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,List.mem_map]
    have eq (D : Chart K 4) : x∈(pick D).carrier ↔ M.mapValue x∈D.carrier := by
      simp [pick,Chart.carrier,read]
    constructor
    · rintro ⟨D,hd,hx⟩
      exact ⟨pick D,⟨D,hd,rfl⟩,(eq D).mpr hx⟩
    · rintro ⟨_,⟨D,hd,rfl⟩,hx⟩
      exact ⟨D,hd,(eq D).mp hx⟩

private theorem productSupport [IsAlgClosed K] (M : NormalForms K 4 4) {b : ℕ} (C : Set (Vec K 4))
    (cx : complexity C b) (image : dimAtMost C 2) (source : dimAtMost (M.mapValue ⁻¹' C) 3) :
    let S := {z : Vec K (4+4) | M.mapValue (front z)∈C ∧ back z∈C}
    complexity S ((8+2*b)+(8+b)+(8+2*b)*(8+b)) ∧ codimAtLeast S 3 := by
  intro S
  let L := LinearMap.funLeft K K (Fin.castAdd 4 : Fin 4 → Fin (4+4))
  let R := LinearMap.funLeft K K (Fin.natAdd 4 : Fin 4 → Fin (4+4))
  have cs : complexity S ((8+2*b)+(8+b)+(8+2*b)*(8+b)) :=
    (complexity_linearPullback L (outputPreimage_complexity M C cx)).inter (complexity_linearPullback R cx)
  have dim : dimAtMost S 5 := by
    apply incidence_dimension_over_head (a:=3) (d:=2) S cs _ source (fun _ hx ↦ hx.1)
    intro p
    apply dimAtMost_subset _ image
    intro v hv
    have mem : back (m:=4) (Fin.append p v)∈C := hv.2
    rwa [show back (m:=4) (Fin.append p v)=v from funext (Fin.append_right p v)] at mem
  exact ⟨cs,Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=5) dim⟩⟩

/-- The exceptional cone controls the nonzero-centre incidence with
both outputs nonzero. A constructible cut with the two original
endpoint masks is allowed, for any geometric displacement and frequency. -/
theorem markedRegularCentreSupport (n : ℕ) :
    ∃ B,∀ (k : Type) [Field k] [NeZero (2:Alg k)] (E : Endpoint k n 4 4)
      (ind : LinearIndependent (Alg k) E.H) (J : Vec (Alg k) 3 →ₗ[Alg k] Vec (Alg k) 4)
      (A : Mat (Alg k) 3) (_inj : Function.Injective J)
      (_plane : ∀ i,∃ c : Alg k,∀ p,eval (J p) (E.H i)=c*quad A p)
      (w : Vec (Alg k) 4) (_axis : ∀ p∈J.range,endpointOutputValue E p∈(Alg k) ∙ w),
      let M := endpointNormalForms E ind
      M.genericallyFinite →
      ∃ W : Set (Vec (Alg k) (4+4)),complexity W B ∧ codimAtLeast W 3 ∧
        ∀ (p v : Vec (Alg k) 4) (S : Set (Vec (Alg k) (4+2))), (∃ b,complexity S b) →
          S⊆twoEndpointFiber M p v →
          (∀ z∈S,(back z 0+back z 1) • front z+back z 1 • p∉J.range) →
          dimAtMost S 3 ∧ (Fin.append p v∉W → dimAtMost S 2) := by
  obtain ⟨b,exceptional⟩ := regularOutputCone
  refine ⟨(8+2*b)+(8+b)+(8+2*b)*(8+b),?_⟩
  intro k _ _ E ind J A inj plane w axis M gen
  let K := Alg k
  obtain ⟨C,cc,cone,image,source,small⟩ := exceptional K M J A inj plane w axis gen
  let W := {z : Vec K (4+4) | M.mapValue (front z)∈C ∧ back z∈C}
  obtain ⟨cW,dW⟩ := productSupport M C cc image source
  refine ⟨W,cW,dW,?_⟩
  intro p v S cx retained off
  obtain ⟨dim,reduced⟩ := regularCentreDimensions M J p v S cx retained off
    C cone (planeConicFour_markedLevels M J A inj plane) small
  refine ⟨dim,fun outside ↦ reduced ?_⟩
  by_cases pOut : M.mapValue p∈C
  · refine Or.inl fun vIn ↦ outside ?_
    change M.mapValue (front (n:=4) (Fin.append p v))∈C ∧ back (m:=4) (Fin.append p v)∈C
    rw [show front (n:=4) (Fin.append p v)=p from funext (Fin.append_left p v),
      show back (m:=4) (Fin.append p v)=v from funext (Fin.append_right p v)]
    exact ⟨pOut,vIn⟩
  · exact Or.inr pOut

end DimensionGrowth.PlaneConicFour
