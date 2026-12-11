/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryDifferential
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryDifferential
import all DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularPairDescent
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Noninjective differentials of five independent ternary quadrics occur
on at most two rays. They are the two possible linear factors of the
single quadratic tensor omitted by the projection of the Veronese. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [NeZero (2:k)]

private def tensorValue (c : Vec k 6) (z : Vec k 3) : k :=
  c 0*z 0^2+2*c 1*z 0*z 1+2*c 2*z 0*z 2+c 3*z 1^2+2*c 4*z 1*z 2+c 5*z 2^2

private theorem tensorValue_squareDifferential (u v z : Vec k 3) :
    tensorValue (squareDifferential u v) z=2*(u ⬝ᵥ z)*(v ⬝ᵥ z) := by
  simp [tensorValue,squareDifferential,dotProduct,Fin.sum_univ_succ]
  ring

private theorem tensorValue_smul (a : k) (c : Vec k 6) (z : Vec k 3) :
    tensorValue (a • c) z=a*tensorValue c z := by simp [tensorValue];ring

private theorem ray_of_kernel_inclusion (p u : Vec k 3) (nu : u≠0)
    (sub : (dotProductEquiv k (Fin 3) p).ker≤(dotProductEquiv k (Fin 3) u).ker) : p∈k ∙ u := by
  let E := dotProductEquiv k (Fin 3)
  have incl : ⨅ (_ : Unit),(E p).ker≤(E u).ker := by simpa using sub
  have member := mem_span_of_iInf_ker_le_ker (L:=fun _ : Unit ↦ E p) incl
  have line : E u∈k ∙ E p := by simpa using member
  obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp line
  have coords : a • p=u := E.injective ((E.map_smul a p).trans eq)
  have nz : a≠0 := fun z ↦ nu (by rw [←coords,z,zero_smul])
  exact Submodule.mem_span_singleton.mpr ⟨a⁻¹,by rw [←coords,inv_smul_smul₀ nz]⟩

/-- Over the field itself the nonzero directions at which the ternary
differential drops rank are contained in two fixed one-dimensional
linear spaces, possibly equal. -/
theorem fiveTernary_jacobianRank_twoRays (M : NormalForms k 3 5) :
    ∃ u v : Vec k 3,u≠0 ∧ v≠0 ∧ ∀ p,(jacobian M.outputs p).rank≤2 → p∈k ∙ u ∨ p∈k ∙ v := by
  classical
  obtain ⟨L,c,_,nc,ker,values⟩ := fiveTernary_projectionCentre M
  have witness {p : Vec k 3} (np : p≠0) (low : (jacobian M.outputs p).rank≤2) :
      ∃ x : Vec k 3,x≠0 ∧ ∃ a : k,a≠0 ∧ squareDifferential p x=a • c := by
    let J := (jacobian M.outputs p).mulVecLin
    have dims := J.finrank_range_add_finrank_ker
    rw [finrank_fin_fun,Matrix.finrank_range_mulVecLin] at dims
    obtain ⟨x,mem,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.one_le_finrank_iff.mp (show 1≤finrank k J.ker by omega))
    have inc : squareDifferential p x∈L.ker := by
      change L (squareDifferential p x)=0
      exact LinearMap.congr_fun (projectedDifferential M L values p).symm x |>.trans (LinearMap.mem_ker.mp mem)
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (ker ▸ inc)
    have nz : a≠0 := fun z ↦ nx ((squareDifferential_injective p np) (by rw [map_zero,←eq,z,zero_smul]))
    exact ⟨x,nx,a,nz,eq.symm⟩
  by_cases hit : ∃ u : Vec k 3,u≠0 ∧ (jacobian M.outputs u).rank≤2
  · obtain ⟨u,nu,ru⟩ := hit
    obtain ⟨v,nv,a,na,first⟩ := witness nu ru
    refine ⟨u,v,nu,nv,fun p low ↦ ?_⟩
    by_cases np : p=0
    · exact Or.inl (np ▸ Submodule.zero_mem _)
    obtain ⟨x,_,b,nb,second⟩ := witness np low
    let E := dotProductEquiv k (Fin 3)
    have sub : ((E p).ker : Set (Vec k 3))⊆((E u).ker : Set (Vec k 3))∪((E v).ker : Set (Vec k 3)) := by
      intro z hz
      have zero : p ⬝ᵥ z=0 := hz
      have van : tensorValue c z=0 := by
        have eq := congrArg (fun t ↦ tensorValue t z) second
        rw [tensorValue_squareDifferential,tensorValue_smul,zero,mul_zero,zero_mul] at eq
        exact (mul_eq_zero.mp eq.symm).resolve_left nb
      have eq := congrArg (fun t ↦ tensorValue t z) first
      rw [tensorValue_squareDifferential,tensorValue_smul,van,mul_zero] at eq
      exact (mul_eq_zero.mp eq).imp_left (fun h ↦ (mul_eq_zero.mp h).resolve_left (NeZero.ne (2:k)))
    exact (plane_le_one_of_union _ _ _ sub).imp (ray_of_kernel_inclusion p u nu) (ray_of_kernel_inclusion p v nv)
  · let a : Vec k 3 := Pi.single 0 1
    have na : a≠0 := by intro z; simpa [a] using congrFun z 0
    exact ⟨a,a,na,na,fun p low ↦ Or.inl ((not_ne_iff.mp fun np ↦ hit ⟨p,np,low⟩) ▸ Submodule.zero_mem _)⟩

theorem fiveTernary_jacobianRank_two_dimension [IsAlgClosed k] (M : NormalForms k 3 5) :
    dimAtMost {p : Vec k 3 | (jacobian M.outputs p).rank≤2} 1 := by
  obtain ⟨u,v,nu,nv,cover⟩ := fiveTernary_jacobianRank_twoRays M
  have line (z : Vec k 3) (nz : z≠0) : dimAtMost ((k ∙ z):Set (Vec k 3)) 1 :=
    dimAtMost_of_affineDim_le ((k ∙ z) : Set (Vec k 3)) (by rw [subspace_affineDim,finrank_span_singleton nz])
  exact dimAtMost_subset (T:=((k ∙ u):Set (Vec k 3))∪((k ∙ v):Set (Vec k 3))) (fun {p} hp ↦ cover p hp) (dimAtMost_union (line u nu) (line v nv))

end DimensionGrowth
