/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointIncidenceFamily
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! Uniform complexity of the nonzero-centre fibre in the two scalar
and normal variables prior to specialization of the shift or output. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth

theorem nonzeroCentreEndpointFiber_complexity (t f : ℕ) :
    ∃ a, ∀ (k : Type) [Field k] [IsAlgClosed k] (M : NormalForms k t f) (p : Vec k t) (v : Vec k f),
      complexity (nonzeroCentreEndpointFiber M p v) a := by
  obtain ⟨b,whole⟩ := twoEndpointFamily_complexity t f
  let d := (t+2)+f*((t+2)+2+1)
  refine ⟨b+d+b*d,?_⟩
  intro k _ _ M p v
  let z := Fin.append p v
  have fibre : {x : Vec k (t+2) | Fin.append z x∈twoEndpointFamily M}=twoEndpointFiber M p v := by
    ext x
    simp only [twoEndpointFamily,joint,Set.mem_ofPred_eq,z,Fin.append_left,Fin.append_right]
    change x∈twoEndpointFiber M (front (Fin.append p v)) (back (Fin.append p v)) ↔ _
    rw [show front (Fin.append p v)=p from funext (Fin.append_left p v),
      show back (Fin.append p v)=v from funext (Fin.append_right p v)]
  have cb : complexity (twoEndpointFiber M p v) b := fibre ▸ (whole k M).fibre z
  let a (i : Fin 2) : Poly k (t+2) := X (i.natAdd t)
  let P (i : Fin f) : Poly k (t+2) := (a 0+a 1)*C (v i)+(a 0*a 1)*C (M.mapValue p i)
  let V (i : Fin f) : Chart k (t+2) := ⟨[],[P i]⟩
  have degree (i) : (P i).totalDegree≤2 := by
    apply (totalDegree_add ..).trans (max_le ?_ ?_)
    · apply (totalDegree_mul ..).trans
      simp only [totalDegree_C,Nat.add_zero]
      exact (totalDegree_add ..).trans (max_le (by simp [a]) (by simp [a]))
    · apply (totalDegree_mul ..).trans
      simp only [totalDegree_C,Nat.add_zero]
      exact (totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_X _).le (totalDegree_X _).le)
  have all : complexity (⋃ i : Fin f,(V i).carrier) d :=
    complexity_iUnion_fin _ fun i ↦ Chart.complexity_carrier (show (V i).bounded 2 by simp [V,Chart.bounded,degree])
  have mem (x : Vec k (t+2)) (i : Fin f) : x∈(V i).carrier ↔
      ((back x 0+back x 1) • v+(back x 0*back x 1) • M.mapValue p) i≠0 := by
    simp [V,Chart.carrier,P,a,back,-Fin.natAdd_eq_addNat]
  have equal : nonzeroCentreEndpointFiber M p v=twoEndpointFiber M p v∩⋃ i : Fin f,(V i).carrier := by
    ext x
    change (x∈twoEndpointFiber M p v ∧ (back x 0+back x 1) • v+(back x 0*back x 1) • M.mapValue p≠0) ↔ _
    simp only [Set.mem_inter_iff,Set.mem_iUnion,mem]
    exact and_congr_right fun _ ↦ Function.ne_iff
  rw [equal]
  exact cb.inter all

end DimensionGrowth
