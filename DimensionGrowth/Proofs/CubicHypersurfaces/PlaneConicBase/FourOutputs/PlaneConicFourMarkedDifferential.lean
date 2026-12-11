/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourMarkedLevels
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointConjugateNormalRank
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums

/-! The count for a maximal linear singular component. The differential of the complete system
drops rank on the marked plane. Projection to four independent outputs can lose at most one rank
off the plane. This identifies the plane intrinsically and controls the projections of the
conjugate maximal linear singular components. -/
public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth.PlaneConicFour
variable {k : Type} [Field k] [NeZero (2:k)]

private def differential (A : Mat k 3) (p : Vec k 4) : Vec k 4 →ₗ[k] Vec k 5 :=
  let tail := LinearMap.funLeft k k (@Fin.succ 3)
  let c (j : Fin 4) := LinearMap.proj (R:=k) (φ:=fun _ : Fin 4 ↦ k) j
  LinearMap.pi (Fin.cons ((dotProductEquiv k (Fin 3) ((2:k) • (A *ᵥ Fin.tail p))).comp tail)
    (fun j ↦ p 0 • c j+p j • c 0))

private theorem differential_injective (A : Mat k 3) (p : Vec k 4) (nz : p 0≠0) :
    Function.Injective (differential A p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u h
  have mixed (j : Fin 4) : p 0*u j+p j*u 0=0 := congrFun h j.succ
  have head : u 0=0 := by
    apply mul_left_cancel₀ nz
    rw [mul_zero]
    exact (mul_eq_zero.mp (show 2*(p 0*u 0)=0 by linear_combination mixed 0)).resolve_left (NeZero.ne _)
  exact funext fun j ↦ (mul_eq_zero.mp (by simpa only [head,mul_zero,add_zero] using mixed j)).resolve_left nz

omit [NeZero (2:k)] in
private theorem complete_increment (A : Mat k 3) (sym : A.IsSymm) (p u : Vec k 4) :
    planeConicFiveValues A (u+p)-planeConicFiveValues A u-planeConicFiveValues A p=differential A p u := by
  funext j
  cases j using Fin.cases with
  | zero =>
    change quad A (Fin.tail (u+p))-quad A (Fin.tail u)-quad A (Fin.tail p)=
      ((2:k) • (A*ᵥFin.tail p)) ⬝ᵥ Fin.tail u
    rw [show Fin.tail (u+p)=Fin.tail p+Fin.tail u from funext fun i ↦ add_comm ..]
    have h := quadratic_difference A sym (0 : Vec k 3) (Fin.tail p) (Fin.tail u)
    change quad A _ + (0 : Vec k 3) ⬝ᵥ _ - (quad A _ + (0 : Vec k 3) ⬝ᵥ _) = (quad A _ + _) + _ ⬝ᵥ _ at h
    simp only [dot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_dotProduct,add_zero] at h
    linear_combination h
  | succ j =>
    change (u 0+p 0)*(u j+p j)-u 0*u j-p 0*p j=p 0*u j+p j*u 0
    ring

private theorem projected_increment (M : NormalForms k 4 4) (x p : Vec k 4) :
    M.mapValue (x+p)-M.mapValue x-M.mapValue p=jacobian M.outputs p *ᵥ x := by
  funext i
  change eval (x+p) (M.outputs i)-eval x (M.outputs i)-eval p (M.outputs i)=(jacobian M.outputs p).row i ⬝ᵥ x
  rw [M.jacobian_quadric_row,quadric_normalIncrement (M.quadratic i)]
  ring

private theorem projectedDifferential (M : NormalForms k 4 4) (e : Vec k 4 ≃ₗ[k] Vec k 4)
    (N : Matrix (Fin 4) (Fin 5) k) (A : Mat k 3) (sym : A.IsSymm)
    (outputs : ∀ z,M.mapValue (e z)=N*ᵥplaneConicFiveValues A z) (p : Vec k 4) :
    (jacobian M.outputs (e p)).mulVecLin.comp e.toLinearMap=N.mulVecLin.comp (differential A p) := by
  apply LinearMap.ext
  intro u
  change jacobian M.outputs (e p) *ᵥ e u=N*ᵥdifferential A p u
  rw [←projected_increment,←map_add,outputs,outputs,outputs,←complete_increment A sym,mulVec_sub,mulVec_sub]

/-- The original marked plane is exactly the rank-at-most-two locus of
the four normal differentials. This also includes the two-line conic. -/
theorem markedPlane_iff_lowRank [Infinite k] (M : NormalForms k 4 4)
    (J : Vec k 3 →ₗ[k] Vec k 4) (A : Mat k 3) (inj : Function.Injective J) (sym : A.IsSymm)
    (plane : ∀ i,∃ c : k,∀ x,eval (J x) (M.outputs i)=c*quad A x) (w : Vec k 4) :
    w∈J.range ↔ (jacobian M.outputs w).rank≤2 := by
  obtain ⟨e,N,marked,injN,outputs⟩ := planeConic_markedProjection M J A inj plane
  obtain ⟨p,rfl⟩ := e.surjective w
  have inside : e p∈J.range ↔ p 0=0 := by
    constructor
    · rintro ⟨u,eq⟩
      exact (congrFun (e.injective ((marked u).trans eq)) 0).symm
    · intro zero
      exact ⟨Fin.tail p,(marked _).symm.trans (congrArg e (zero ▸ Fin.cons_self_tail p))⟩
  rw [inside,←finrank_range_mulVecLin]
  let D := (jacobian M.outputs (e p)).mulVecLin
  let T := differential A p
  have comp : D.comp e.toLinearMap=N.mulVecLin.comp T := projectedDifferential M e N A sym outputs p
  have range : D.range=T.range.map N.mulVecLin := by
    rw [←LinearMap.range_comp,←comp,LinearMap.range_comp_of_range_eq_top _ e.range]
  change p 0=0 ↔ finrank k D.range≤2
  rw [range]
  constructor
  · intro zero
    let C : Vec k 2 →ₗ[k] Vec k 5 := LinearMap.pi (Fin.cons
      (LinearMap.proj (R:=k) (φ:=fun _ : Fin 2 ↦ k) 0)
      (fun j ↦ p j • LinearMap.proj (R:=k) (φ:=fun _ : Fin 2 ↦ k) 1))
    have sub : T.range≤C.range := by
      rintro _ ⟨u,rfl⟩
      refine ⟨![T u 0,u 0],funext fun j ↦ ?_⟩
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        change p j*u 0=p 0*u j+p j*u 0
        rw [zero,zero_mul,zero_add]
    exact (Submodule.finrank_map_le ..).trans ((Submodule.finrank_mono sub).trans
      (C.finrank_range_le.trans_eq (finrank_fin_fun ..)))
  · intro low
    by_contra nz
    have tr : finrank k T.range=4 := (LinearMap.finrank_range_of_inj
      (differential_injective A p nz)).trans (finrank_fin_fun ..)
    have rankN : N.rank=4 := by
      rw [←Matrix.rank_transpose,←finrank_range_mulVecLin,LinearMap.finrank_range_of_inj injN,finrank_fin_fun]
    have nullity := N.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,rankN,finrank_fin_fun] at nullity
    let U := N.mulVecLin.comp T.range.subtype
    have ur : U.range=T.range.map N.mulVecLin := by rw [LinearMap.range_comp,Submodule.range_subtype]
    have ki : U.ker.map T.range.subtype ≤ N.mulVecLin.ker := by
      rintro _ ⟨u,hu,rfl⟩
      exact hu
    have kdim : finrank k U.ker≤finrank k N.mulVecLin.ker :=
      (Submodule.equivMapOfInjective T.range.subtype T.range.subtype_injective U.ker).finrank_eq.trans_le (Submodule.finrank_mono ki)
    have dim := U.finrank_range_add_finrank_ker
    rw [ur,tr] at dim
    omega

/-- Every conjugate of the coefficient space projects into the marked
plane, even when that plane and the four normal coordinates are geometric. -/
theorem conjugateFreeProjects {k : Type} [Field k] [NeZero (2:Alg k)] {n : ℕ}
    (E : Endpoint k n 4 4) (ind : LinearIndependent (Alg k) E.H)
    (J : Vec (Alg k) 3 →ₗ[Alg k] Vec (Alg k) 4) (A : Mat (Alg k) 3) (inj : Function.Injective J)
    (sym : A.IsSymm) (plane : ∀ i,∃ c : Alg k,∀ x,eval (J x) (E.H i)=c*quad A x)
    (σ : Alg k ≃ₐ[k] Alg k) :
    (geometricPlaneAction n σ (geometricEndpointFreePlane E)).map (endpointNormalProjection E)≤J.range := by
  let M := endpointNormalForms E ind
  let Z := (geometricPlaneAction n σ (geometricEndpointFreePlane E)).map (endpointNormalProjection E)
  obtain ⟨V,rank,variation⟩ := endpointConjugate_variationRank E (NeZero.ne _) σ
  have roots (x) (hx : x∈Z) : M.mapValue x=0 := by
    obtain ⟨v,hv,rfl⟩ := hx
    exact funext (endpointConjugate_normalZero E (NeZero.ne _) σ v hv)
  intro x hx
  apply (markedPlane_iff_lowRank M J A inj sym plane x).mpr
  let D := (jacobian M.outputs x).mulVecLin
  have mixed (u) : D u=M.mapValue (u+x)-M.mapValue u := by
    change jacobian M.outputs x *ᵥ u=_
    rw [←projected_increment,roots x hx,sub_zero]
  have range : D.range≤V := by
    rintro _ ⟨u,rfl⟩
    rw [mixed]
    exact variation x hx u
  have ker : Z≤D.ker := by
    intro u hu
    change D u=0
    rw [mixed,roots _ (Z.add_mem hu hx),roots _ hu,sub_zero]
  have cap := (Submodule.finrank_mono range).trans rank
  have complement : finrank (Alg k) Z≤finrank (Alg k) D.ker := Submodule.finrank_mono ker
  have sum := D.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at sum
  change finrank (Alg k) D.range≤finrank (Alg k) Z at cap
  rw [←finrank_range_mulVecLin]
  change finrank (Alg k) D.range≤2
  have le : finrank (Alg k) D.range≤finrank (Alg k) D.ker := cap.trans complement
  omega

end DimensionGrowth.PlaneConicFour
