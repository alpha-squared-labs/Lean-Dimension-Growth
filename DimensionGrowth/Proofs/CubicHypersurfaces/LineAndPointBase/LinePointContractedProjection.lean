/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedPlane
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourPolarOrbit
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveModel
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourMarkedLevels

/-! In the contracted four-output case the rank-two Jacobian locus
recovers the marked hyperplane. The projection of the complete system
has a one-dimensional kernel, so there is at most one exterior base point. -/
public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]

omit [IsAlgClosed k] [NeZero (2:k)] in
theorem squareQuad (v x : Vec k 3) : quad (vecMulVec v v) x=(v ⬝ᵥ x)^2 := by
  change x ⬝ᵥ (vecMulVec v v *ᵥ x)=_
  rw [vecMulVec_mulVec,dotProduct_smul,dotProduct_comm x v,pow_two]
  rfl

/-- The complete coordinates are a binary square and the four products
of the plane equation with the source coordinates. -/
theorem contractedProjection (M : NormalForms k 4 4) (U : Submodule k (Vec k 4))
    (two : finrank k U=2) (line : linearPoints U⊆M.base) (fin : (M.base \ linearPoints U).Finite)
    (y : Vec k 4) (ny : y≠0) (surface : 2≤affineDim (M.fiber y)) :
    ∃ (J : Vec k 3 →ₗ[k] Vec k 4) (v : Vec k 3) (e : Vec k 4 ≃ₗ[k] Vec k 4)
      (N : Matrix (Fin 4) (Fin 5) k),Function.Injective J ∧ U≤J.range ∧ v≠0 ∧ finrank k N.mulVecLin.ker=1 ∧
      (∀ x,e (Fin.cons 0 x)=J x) ∧ (∀ x,J x∈U ↔ v ⬝ᵥ x=0) ∧
      (∀ z,M.mapValue (e z)=N*ᵥplaneConicFiveValues (vecMulVec v v) z) ∧
      (∀ w,w∈J.range ↔ (jacobian M.outputs w).rank≤2) ∧
      ∀ w∈J.range,M.mapValue w=0 → w∈U := by
  obtain ⟨J,v,s,inj,sub,nv,ns,form,roots⟩ := contractedPlane_of_surface M (by decide) U two line fin y ny surface
  let A := vecMulVec v v
  have sym : A.IsSymm := IsSymm.ext fun _ _ ↦ mul_comm ..
  have plane (i) : ∃ c : k,∀ x,eval (J x) (M.outputs i)=c*quad A x := by
    refine ⟨s*y i,fun x ↦ ?_⟩
    have h := congrFun (form x) i
    change eval (J x) (M.outputs i)=s*(v ⬝ᵥ x)^2*y i at h
    rw [h,squareQuad]
    ring
  obtain ⟨e,N,atZero,ind,values⟩ := planeConic_markedProjection M J A inj plane
  have rank : N.rank=4 := by
    rw [←Matrix.rank_transpose,←finrank_range_mulVecLin,LinearMap.finrank_range_of_inj ind,finrank_fin_fun]
  have ker := N.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rank,finrank_fin_fun] at ker
  refine ⟨J,v,e,N,inj,sub,nv,by omega,atZero,roots,values,PlaneConicFour.markedPlane_iff_lowRank M J A inj sym plane,?_⟩
  rintro _ ⟨x,rfl⟩ on
  apply (roots x).mpr
  rw [form,smul_eq_zero] at on
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (on.resolve_right ny)).resolve_left ns)

/-- On the complement of the contracted hyperplane the projective base
consists of at most one point, also when that point is absent. -/
theorem contractedExterior_unique (M : NormalForms k 4 4) (U : Submodule k (Vec k 4))
    (two : finrank k U=2) (line : linearPoints U⊆M.base) (fin : (M.base \ linearPoints U).Finite)
    (y : Vec k 4) (ny : y≠0) (surface : 2≤affineDim (M.fiber y)) :
    (M.base \ linearPoints U).Subsingleton := by
  obtain ⟨J,v,e,N,_,_,_,ker,marked,_,values,_,only⟩ := contractedProjection M U two line fin y ny surface
  let A := vecMulVec v v
  have outside {p : Point k 4} (hp : p∈M.base \ linearPoints U) : (e.symm p.rep) 0≠0 := by
    intro zero
    have same : Fin.cons (0:k) (Fin.tail (e.symm p.rep))=e.symm p.rep := zero ▸ Fin.cons_self_tail _
    exact hp.2 (only p.rep ⟨Fin.tail (e.symm p.rep),(marked _).symm.trans ((congrArg e same).trans (e.apply_symm_apply _))⟩ hp.1)
  obtain ⟨d,nd,sp⟩ := finrank_eq_one_iff'.mp ker
  have ray (p : Point k 4) (hp : p∈M.base \ linearPoints U) :
      ∃ c : k,c≠0 ∧ (e.symm p.rep)=c • Fin.tail d.val := by
    let z := e.symm p.rep
    have h : planeConicFiveValues A z∈N.mulVecLin.ker := (values z).symm.trans (by simpa only [z,e.apply_symm_apply] using (show M.mapValue p.rep=0 from hp.1))
    obtain ⟨a,eq⟩ := sp ⟨_,h⟩
    have tail : a • Fin.tail d.val=z 0 • z := congrArg (fun b : N.mulVecLin.ker ↦ Fin.tail b.val) eq
    have nz := outside hp
    change z 0≠0 at nz
    have na : a≠0 := by
      intro az
      have zero := congrFun tail 0
      change a*d.val 1=z 0*z 0 at zero
      exact (mul_ne_zero nz nz) (by simpa [az] using zero.symm)
    refine ⟨(z 0)⁻¹*a,mul_ne_zero (inv_ne_zero nz) na,?_⟩
    rw [mul_smul,tail,inv_smul_smul₀ nz]
  intro p hp q hq
  obtain ⟨a,na,ha⟩ := ray p hp
  obtain ⟨b,nb,hb⟩ := ray q hq
  have eq : (a/b) • q.rep=p.rep := by
    apply e.symm.injective
    rw [map_smul,hb,smul_smul,div_mul_cancel₀ _ nb,←ha]
  rw [←p.mk_rep,←q.mk_rep]
  exact (Projectivization.mk_eq_mk_iff' k ..).mpr ⟨_,eq⟩

end DimensionGrowth.LinePoint
