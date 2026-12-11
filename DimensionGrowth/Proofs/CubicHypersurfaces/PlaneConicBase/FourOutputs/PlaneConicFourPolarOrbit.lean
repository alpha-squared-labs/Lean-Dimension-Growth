/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourMarkedDifferential
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointComponentPlaneOrbit
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSkewLineModel
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent

/-! The marked plane of the count for a maximal linear singular component is determined by the coefficient
space. The kernel of its mixed differential can be read from the free
polars before any normal coordinates are chosen. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.PlaneConicFour
variable {k : Type} [Field k] {n : ℕ}
local notation "Ω" => Alg k

private def polarKernelTest (F : Poly Ω n) (S : Submodule Ω (Vec Ω n)) (x : Vec Ω n) : Prop :=
  ∃ V : Submodule Ω (Vec Ω n), n≤finrank Ω V+2 ∧
    ∀ u∈V,∀ a∈S,eval (x+u) (polar F a)=eval (x-u) (polar F a)

private theorem lowRank_iff_test [NeZero (2:Ω)] (E : Endpoint k n 4 4) (ind : LinearIndependent Ω E.H)
    (x : Vec Ω n) :
    (jacobian E.H (E.frame x).2).rank≤2 ↔ polarKernelTest (geometric E.F) (geometricEndpointFreePlane E) x := by
  let N := endpointNormalProjection E
  let M := endpointNormalForms E ind
  let B := (jacobian E.H (N x)).mulVecLin
  let D := B.comp N
  have onto : Function.Surjective N := fun v ↦ ⟨E.frame.symm (0,v),congrArg Prod.snd (E.frame.apply_symm_apply _)⟩
  have rd : finrank Ω D.range=(jacobian E.H (E.frame x).2).rank := by
    rw [LinearMap.range_comp_of_range_eq_top B (LinearMap.range_eq_top.mpr onto)]
    exact finrank_range_mulVecLin _
  have dim := D.finrank_range_add_finrank_ker
  rw [rd,finrank_fin_fun] at dim
  have read (a : Vec Ω n) (free : a∈geometricEndpointFreePlane E) (v : Vec Ω n) :
      eval v (polar (geometric E.F) a)=dot (E.frame a).1 (M.mapValue (N v)) := by
    rw [normalModel_freePolar M E.frame.toLinearMap E.eqn a free,eval_linearPullback]
    simp [dot,N,endpointNormalProjection,NormalForms.mapValue,smul_eq_C_mul]
  have test (u : Vec Ω n) : u∈D.ker ↔ ∀ a∈geometricEndpointFreePlane E,
      eval (x+u) (polar (geometric E.F) a)=eval (x-u) (polar (geometric E.F) a) := by
    have chord := M.quadraticValue_chord (N x) (N u)
    have equiv : D u=0 ↔ M.mapValue (N (x+u))=M.mapValue (N (x-u)) := by
      rw [N.map_add,N.map_sub]
      conv_rhs => rw [←sub_eq_zero,chord,smul_eq_zero]
      exact ⟨Or.inr,fun h ↦ h.resolve_left (NeZero.ne _)⟩
    change D u=0 ↔ _
    rw [equiv]
    constructor
    · intro same a free
      rw [read a free,read a free,same]
    · intro h
      funext i
      let a := E.frame.symm (Pi.single i 1,0)
      have val : E.frame a=(Pi.single i 1,0) := E.frame.apply_symm_apply _
      have free : a∈geometricEndpointFreePlane E := congrArg Prod.snd val
      have eq := h a free
      rw [read _ free,read _ free,val] at eq
      simpa [dot,Pi.single_apply] using eq
  constructor
  · intro rank
    exact ⟨D.ker,by omega,fun u hu ↦ (test u).mp hu⟩
  · rintro ⟨V,big,van⟩
    have below : V≤D.ker := fun u hu ↦ (test u).mpr (van u hu)
    have cap : finrank Ω V≤finrank Ω D.ker := Submodule.finrank_mono below
    omega

private theorem conjugateTest (F : Poly k n) (S : Submodule Ω (Vec Ω n)) (x : Vec Ω n)
    (σ : Ω ≃ₐ[k] Ω) (test : polarKernelTest (geometric F) S x) :
    polarKernelTest (geometric F) (geometricPlaneAction n σ S) (extendVec σ.toRingHom x) := by
  obtain ⟨V,dim,van⟩ := test
  refine ⟨geometricPlaneAction n σ V,(geometricPlaneAction_finrank σ V) ▸ dim,?_⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨a,ha,rfl⟩
  have plus : extendVec σ.toRingHom x+extendVec σ.toRingHom u=extendVec σ.toRingHom (x+u) :=
    funext fun _ ↦ (σ.map_add ..).symm
  have minus : extendVec σ.toRingHom x-extendVec σ.toRingHom u=extendVec σ.toRingHom (x-u) :=
    funext fun _ ↦ (σ.map_sub ..).symm
  let c := extendVec (n:=n) σ.toRingHom
  change eval (c x+c u) (polar (geometric F) (c a))=eval (c x-c u) (polar (geometric F) (c a))
  dsimp only [c]
  rw [plus,minus,conjugatePolar_eval,conjugatePolar_eval,van u hu a ha]

/-- The orbit of the marked hyperplane has bounded cardinality. Every
member contains the full original coefficient space. -/
theorem markedOrbit [NeZero (2:Ω)] (E : Endpoint k n 4 4) (ind : LinearIndependent Ω E.H)
    (cod : singularCodim E.F 3) (J : Vec Ω 3 →ₗ[Ω] Vec Ω 4) (A : Mat Ω 3)
    (inj : Function.Injective J) (sym : A.IsSymm) (plane : ∀ i,∃ c : Ω,∀ x,eval (J x) (E.H i)=c*quad A x) :
    let P := J.range.comap (endpointNormalProjection E)
    ∃ planes : Finset (Submodule Ω (Vec Ω n)),planes.card≤3*2^n ∧
      (∀ W,W∈planes ↔ ∃ σ : Ω ≃ₐ[k] Ω,geometricPlaneAction n σ P=W) ∧
      ∀ W∈planes,finrank Ω W+1=n ∧ geometricEndpointFreePlane E≤W := by
  intro P
  let N := endpointNormalProjection E
  let S := geometricEndpointFreePlane E
  have onto : Function.Surjective N := fun z ↦ ⟨E.frame.symm (0,z),congrArg Prod.snd (E.frame.apply_symm_apply _)⟩
  have dim := quotientComap_finrank N onto J.range
  rw [LinearMap.finrank_range_of_inj inj,finrank_fin_fun] at dim
  have size := N.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at size
  have rankP : finrank Ω P+1=n := by change 3+finrank Ω N.ker=finrank Ω P at dim; omega
  have mem (v) : v∈P ↔ polarKernelTest (geometric E.F) S v :=
    (markedPlane_iff_lowRank (endpointNormalForms E ind) J A inj sym plane (N v)).trans (lowRank_iff_test E ind v)
  apply endpointComponentPlaneOrbit E ind (by decide) cod P 1 rankP
  · intro σ fixes
    apply Submodule.eq_of_le_of_finrank_eq _ (geometricPlaneAction_finrank σ P)
    rintro _ ⟨v,hv,rfl⟩
    apply (mem _).mpr
    have h := conjugateTest E.F (geometricEndpointFreePlane E) v σ ((mem v).mp hv)
    rw [fixes] at h
    exact h
  · intro σ
    exact Submodule.map_le_iff_le_comap.mp (conjugateFreeProjects E ind J A inj sym plane σ)

end DimensionGrowth.PlaneConicFour
