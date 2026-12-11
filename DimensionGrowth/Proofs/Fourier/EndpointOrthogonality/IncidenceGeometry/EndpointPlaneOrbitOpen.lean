/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointGaloisHull
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! The descended complement of an orbit of linear subspaces in the
four-normal endpoint. Containment of the free space lets the open be tested
on normal coordinates. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Form the endpoint after deleting the complete geometric orbit of `P`.
Both complexity bounds are uniform in the original field and the frame. -/
theorem endpointOfPlaneOrbitOfCodimension (n f c : ℕ) : ∃ b : ℕ, ∀ (k : Type) [Field k]
    (F : Poly k n) (M : NormalForms (Alg k) 4 f)
    (e : Vec (Alg k) n ≃ₗ[Alg k] Vec (Alg k) f × Vec (Alg k) 4),
    (∀ x,eval x (geometric F)=dot (e x).1 (M.mapValue (e x).2)+eval (e x).2 M.residual) →
    ∀ (P : Submodule (Alg k) (Vec (Alg k) n)) (planes : Finset (Submodule (Alg k) (Vec (Alg k) n))),
    planes.card≤3*2^n → (∀ W,W∈planes ↔ ∃ σ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction n σ P=W) →
    (∀ W∈planes,finrank (Alg k) W+c=n ∧ ((LinearMap.snd (Alg k) (Vec (Alg k) f) (Vec (Alg k) 4)).comp e.toLinearMap).ker≤W) →
    ∃ A : Endpoint k n f 4,A.F=F ∧ A.frame=e ∧ A.H=M.outputs ∧ A.G=M.residual ∧ complexity A.openSet b ∧
      complexity A.normalOpen (4+b) ∧ (∀ u∈A.normalOpen,e.symm (0,u)∉P) ∧ codimAtLeast A.openSetᶜ c ∧
      complexity A.openSetᶜ (n+(3*2^n)*(n+(n+1)+1)) ∧ (∀ x,x∈A.openSetᶜ ↔ ∃ W∈planes,x∈W) := by
  classical
  let d := n+(3*2^n)*(n+(n+1)+1)
  obtain ⟨b,compl⟩ := constructibleComplement_bound n d
  refine ⟨b,?_⟩
  intro k _ F M e val P planes card orbit props
  let K := Alg k
  let N := (LinearMap.snd K (Vec K f) (Vec K 4)).comp e.toLinearMap
  let index := (Fintype.equivFin planes).symm
  let W (i : Fin (Fintype.card planes)) : Set (Vec K n) := (index i).val
  let Z := ⋃ i,W i
  have member (x) : x∈Z ↔ ∃ U∈planes,x∈U := by
    constructor
    · intro h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      exact ⟨(index i).val,(index i).property,hi⟩
    · rintro ⟨U,hU,hx⟩
      obtain ⟨i,hi⟩ := index.surjective ⟨U,hU⟩
      apply Set.mem_iUnion.mpr
      refine ⟨i,?_⟩
      change x∈(index i).val
      rw [hi]
      exact hx
  have cZ : complexity Z d := by
    apply (complexity_iUnion_fin W (fun i ↦ quadricZeroCentre_linearSpace_complexity (index i).val)).enlarge
    change n+Fintype.card planes*(n+(n+1)+1)≤n+(3*2^n)*(n+(n+1)+1)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simpa using card)) _
  have openComplex := compl K Z cZ
  have self : P∈planes := (orbit P).mpr ⟨AlgEquiv.refl,SetLike.coe_injective (Set.image_id _)⟩
  have room : c≤n := by have dim := (props P self).1; omega
  have dim (i) : dimAtMost (W i) ((n-c:ℕ):ℤ) := by
    let U := (index i).val
    have rk : finrank K U+c=n := (props U (index i).property).1
    exact dimAtMost_of_affineDim_le (d:=n-c) (U:Set (Vec K n)) ((subspace_affineDim U).le.trans (by exact_mod_cast (show finrank K U≤n-c by omega)))
  have cod : codimAtLeast Z c := Or.inr ⟨room,affineDim_le_of_dimAtMost (d:=n-c) (dimAtMost_iUnion_fin W dim)⟩
  have forward (σ : K ≃ₐ[k] K) (x) (hx : x∈Z) : extendVec σ.toRingHom x∈Z := by
    obtain ⟨U,hU,mem⟩ := (member x).mp hx
    obtain ⟨τ,rfl⟩ := (orbit U).mp hU
    exact (member _).mpr ⟨_,(orbit _).mpr ⟨τ.trans σ,(endpointAction_comp P σ τ).symm⟩,⟨x,mem,rfl⟩⟩
  have stable (σ : K ≃ₐ[k] K) (x : Vec K n) : extendVec σ.toRingHom x∈Z ↔ x∈Z := by
    refine ⟨fun hx ↦ ?_,forward σ x⟩
    have h := forward σ.symm _ hx
    simpa only [show extendVec σ.symm.toRingHom (extendVec σ.toRingHom x)=x from funext fun i ↦ σ.symm_apply_apply _] using h
  let lift := e.symm.toLinearMap.comp (LinearMap.inr K (Vec K f) (Vec K 4))
  have read (u : Vec K 4) : (e (lift u)).2=u := congrArg Prod.snd (e.apply_symm_apply (0,u))
  have factor (x) : x∈Z ↔ lift (N x)∈Z := by
    have inside (U) (hU : U∈planes) : x-lift (N x)∈U := (props U hU).2 (show N (x-lift (N x))=0 from by
      rw [map_sub,show N (lift (N x))=N x from read _,sub_self])
    constructor
    · intro h;obtain ⟨U,hU,hx⟩ := (member x).mp h
      exact (member _).mpr ⟨U,hU,by simpa using U.sub_mem hx (inside U hU)⟩
    · intro h;obtain ⟨U,hU,hx⟩ := (member _).mp h
      exact (member _).mpr ⟨U,hU,by simpa using U.add_mem (inside U hU) hx⟩
  let A : Endpoint k n f 4 := ⟨F,Zᶜ,lift ⁻¹' Zᶜ,e,M.outputs,M.quadratic,M.residual,M.cubic,
    fun x ↦ not_congr (factor x),fun σ x ↦ not_congr (stable σ x),val⟩
  refine ⟨A,rfl,rfl,rfl,rfl,openComplex,complexity_linearPullback lift openComplex,?_,?_,?_,?_⟩
  · exact fun _ hu hP ↦ hu ((member _).mpr ⟨P,self,hP⟩)
  · simpa only [A,compl_compl] using cod
  · simpa only [A,compl_compl] using cZ
  · simpa only [A,compl_compl] using member

/-- The codimension-two orbit used for the base-line endpoint. -/
theorem endpointOfPlaneOrbit (n f : ℕ) : ∃ b : ℕ, ∀ (k : Type) [Field k]
    (F : Poly k n) (M : NormalForms (Alg k) 4 f)
    (e : Vec (Alg k) n ≃ₗ[Alg k] Vec (Alg k) f × Vec (Alg k) 4),
    (∀ x,eval x (geometric F)=dot (e x).1 (M.mapValue (e x).2)+eval (e x).2 M.residual) →
    ∀ (P : Submodule (Alg k) (Vec (Alg k) n)) (planes : Finset (Submodule (Alg k) (Vec (Alg k) n))),
    planes.card≤3*2^n → (∀ W,W∈planes ↔ ∃ σ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction n σ P=W) →
    (∀ W∈planes,finrank (Alg k) W+2=n ∧ ((LinearMap.snd (Alg k) (Vec (Alg k) f) (Vec (Alg k) 4)).comp e.toLinearMap).ker≤W) →
    ∃ A : Endpoint k n f 4,A.F=F ∧ A.frame=e ∧ A.H=M.outputs ∧ A.G=M.residual ∧ complexity A.openSet b ∧
      complexity A.normalOpen (4+b) ∧ (∀ u∈A.normalOpen,e.symm (0,u)∉P) ∧ codimAtLeast A.openSetᶜ 2 ∧
      complexity A.openSetᶜ (n+(3*2^n)*(n+(n+1)+1)) ∧ (∀ x,x∈A.openSetᶜ ↔ ∃ W∈planes,x∈W) :=
  endpointOfPlaneOrbitOfCodimension n f 2

end DimensionGrowth
