/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointConjugateNormalRank
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois

/-! When four-dimensional conjugate free planes have a finite normal
base, they either lie in one pair's sum or share a rational three-plane. -/

@[expose] public noncomputable section
open Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t : ℕ}

private theorem originalPlaneSelfAction (U : Submodule (Alg k) (Vec (Alg k) n)) :
    geometricPlaneAction n (AlgEquiv.refl (R := k) (A₁ := Alg k)) U = U := by
  apply SetLike.coe_injective
  rw [endpointAction_image]
  exact Set.image_id _

private theorem conjugateIntersectionRank (E : Endpoint k n f t)
    (indep : LinearIndependent (Alg k) E.H) (finite : (endpointNormalForms E indep).base.Finite)
    (two : (2 : Alg k) ≠ 0) (σ : Alg k ≃ₐ[k] Alg k) :
    f ≤ finrank (Alg k) (geometricEndpointFreePlane E ⊓
      geometricPlaneAction n σ (geometricEndpointFreePlane E) : Submodule (Alg k) (Vec (Alg k) n)) + 1 := by
  let U := geometricEndpointFreePlane E
  let V := geometricPlaneAction n σ U
  let I := V.comap (endpointFreeLift E)
  have image : I.map (endpointFreeLift E) = U ⊓ V := by
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      refine ⟨?_,ha⟩
      change (E.frame (E.frame.symm (a,0))).2 = 0
      rw [E.frame.apply_symm_apply]
    · rintro ⟨hu,hv⟩
      have id : endpointFreeLift E (E.frame z).1 = z := by
        apply E.frame.injective
        change E.frame (E.frame.symm ((E.frame z).1,0)) = E.frame z
        rw [E.frame.apply_symm_apply]
        exact Prod.ext rfl hu.symm
      exact ⟨(E.frame z).1,show endpointFreeLift E _ ∈ V by rw [id]; exact hv,id⟩
  have inj : Function.Injective (endpointFreeLift E) := fun a b h ↦ congrArg Prod.fst (E.frame.symm.injective h)
  have eq := (Submodule.equivMapOfInjective _ inj I).finrank_eq
  rw [image] at eq
  have split := endpointFreeIntersectionRank E V
  have small := endpointConjugate_projectionRank E two indep finite σ
  have rk := (geometricPlaneAction_finrank σ U).trans (endpointFramePlane_finrank E.frame)
  change finrank (Alg k) I+finrank (Alg k) (V.map (endpointNormalProjection E)) = finrank (Alg k) V at split
  change finrank (Alg k) (V.map (endpointNormalProjection E)) ≤ 1 at small
  change finrank (Alg k) V = f at rk
  change f ≤ finrank (Alg k) (U ⊓ V : Submodule (Alg k) (Vec (Alg k) n))+1
  omega

/-- Every pair in the geometric orbit meets along a hyperplane or the
entire free plane. This holds at every finite projective base. -/
theorem endpointConjugatePair_intersectionRank (E : Endpoint k n f t)
    (indep : LinearIndependent (Alg k) E.H) (finite : (endpointNormalForms E indep).base.Finite)
    (two : (2 : Alg k) ≠ 0) (σ τ : Alg k ≃ₐ[k] Alg k) :
    let U := geometricEndpointFreePlane E
    f ≤ finrank (Alg k) (geometricPlaneAction n σ U ⊓ geometricPlaneAction n τ U : Submodule (Alg k) (Vec (Alg k) n)) + 1 := by
  intro U
  let γ := τ.trans σ.symm
  have rank := conjugateIntersectionRank E indep finite two γ
  have apply := geometricPlaneAction_finrank σ (U ⊓ geometricPlaneAction n γ U)
  have cancel : γ.trans σ = τ := AlgEquiv.ext (fun x ↦ σ.apply_symm_apply _)
  rw [(geometricPlaneAction n σ).map_inf,endpointAction_comp,cancel] at apply
  rw [apply]
  exact rank

private theorem commonStar_of_outer {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {s : ℕ} (P Q R : Submodule K V) (rp : finrank K P = s+1)
    (rr : finrank K R = s+1) (distinct : ¬P ≤ Q) (outer : ¬R ≤ P ⊔ Q)
    (pq : s ≤ finrank K (P ⊓ Q : Submodule K V)) (pr : s ≤ finrank K (P ⊓ R : Submodule K V)) (qr : s ≤ finrank K (Q ⊓ R : Submodule K V)) :
    finrank K (P ⊓ Q : Submodule K V) = s ∧ (P ⊔ Q) ⊓ R = P ⊓ Q := by
  let I := P ⊓ Q
  let A := (P ⊔ Q) ⊓ R
  have ri : finrank K I = s := by
    have lt : I < P := lt_of_le_of_ne inf_le_left (fun h ↦ distinct (h ▸ inf_le_right))
    have d := Submodule.finrank_lt_finrank_of_lt lt
    change s ≤ finrank K I at pq
    omega
  have ra : finrank K A ≤ s := by
    have lt : A < R := lt_of_le_of_ne inf_le_right (fun h ↦ outer (h ▸ inf_le_left))
    have d := Submodule.finrank_lt_finrank_of_lt lt
    omega
  have eP : P ⊓ R = A := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ le_sup_left) (ra.trans pr)
  have eQ : Q ⊓ R = A := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ le_sup_right) (ra.trans qr)
  have inside : A ≤ I := le_inf (eP ▸ inf_le_left) (eQ ▸ inf_le_left)
  exact ⟨ri,Submodule.eq_of_le_of_finrank_le inside (by change finrank K I ≤ finrank K A; rw [ri,←eP]; exact pr)⟩

private theorem commonStar_intersection {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {ι : Type} {s : ℕ} (T : ι → Submodule K V) (rank : ∀ i, finrank K (T i) = s+1)
    (touch : ∀ i j, s ≤ finrank K (T i ⊓ T j : Submodule K V)) (i j r : ι) (ij : ¬T i ≤ T j) (off : ¬T r ≤ T i ⊔ T j) :
    finrank K (⨅ t, T t : Submodule K V) = s := by
  let I := T i ⊓ T j
  have geom := commonStar_of_outer _ _ _ (rank i) (rank r) ij off (touch i j) (touch i r) (touch j r)
  have core : ∀ t, I ≤ T t := by
    intro t
    by_cases contained : T t ≤ T i ⊔ T j
    · have inc : T t ⊓ T r ≤ I := by
        change T t ⊓ T r ≤ T i ⊓ T j
        rw [←geom.2]
        exact inf_le_inf_right _ contained
      have eq : T t ⊓ T r = I := Submodule.eq_of_le_of_finrank_le inc (geom.1 ▸ touch t r)
      exact eq ▸ inf_le_left
    · have own := commonStar_of_outer _ _ _ (rank i) (rank t) ij contained (touch i j) (touch i t) (touch j t)
      change T i ⊓ T j ≤ T t
      rw [←own.2]
      exact inf_le_right
  have eq : (⨅ t, T t) = I := le_antisymm (le_inf (iInf_le T i) (iInf_le T j)) (le_iInf core)
  exact eq ▸ geom.1

def endpointGaloisCore (E : Endpoint k n f t) : Submodule (Alg k) (Vec (Alg k) n) :=
  ⨅ σ : Alg k ≃ₐ[k] Alg k, geometricPlaneAction n σ (geometricEndpointFreePlane E)

theorem endpointGaloisCore_stable (E : Endpoint k n f t) (σ : Alg k ≃ₐ[k] Alg k) :
    extendVec (n := n) σ.toRingHom '' (endpointGaloisCore E : Set _) = (endpointGaloisCore E : Set _) := by
  let orbit (τ : Alg k ≃ₐ[k] Alg k) := geometricPlaneAction n τ (geometricEndpointFreePlane E)
  have surj : Function.Surjective (fun τ : Alg k ≃ₐ[k] Alg k ↦ τ.trans σ) := fun γ ↦
    ⟨γ.trans σ.symm,AlgEquiv.ext fun x ↦ σ.apply_symm_apply _⟩
  have stable : geometricPlaneAction n σ (endpointGaloisCore E) = endpointGaloisCore E := calc
    _ = ⨅ τ, geometricPlaneAction n σ (orbit τ) := (geometricPlaneAction n σ).map_iInf orbit
    _ = ⨅ τ, orbit (τ.trans σ) := iInf_congr fun τ ↦ endpointAction_comp _ σ τ
    _ = _ := surj.iInf_comp orbit
  rw [←endpointAction_image,stable]

/-- In the four-output case the geometric data produce either the
already estimated two-plane hull or a common free three-plane over
the original finite field. -/
theorem endpointFourOutput_rationalCore [Fintype k] (E : Endpoint k n 4 4)
    (indep : LinearIndependent (Alg k) E.H) (finite : (endpointNormalForms E indep).base.Finite)
    (two : (2 : Alg k) ≠ 0) :
    let U := geometricEndpointFreePlane E
    (∃ σ : Alg k ≃ₐ[k] Alg k, ∀ τ : Alg k ≃ₐ[k] Alg k, geometricPlaneAction n τ U ≤ U ⊔ geometricPlaneAction n σ U) ∨
    (∃ I : Submodule k (Vec k n), finrank k I = 3 ∧ baseSpace I = endpointGaloisCore E) := by
  classical
  intro U
  let P (σ : Alg k ≃ₐ[k] Alg k) := geometricPlaneAction n σ U
  let id := AlgEquiv.refl (R := k) (A₁ := Alg k)
  have one : P id = U := originalPlaneSelfAction U
  by_cases pair : ∃ σ, ∀ τ, P τ ≤ U ⊔ P σ
  · exact Or.inl pair
  apply Or.inr
  obtain ⟨σ,foreign⟩ : ∃ σ, ¬U ≤ P σ := by
    by_contra! all
    apply pair
    refine ⟨id,fun τ ↦ ?_⟩
    have eq : U = P τ := Submodule.eq_of_le_of_finrank_eq (all τ) (geometricPlaneAction_finrank τ U).symm
    exact eq ▸ le_sup_left
  obtain ⟨τ,off⟩ := not_forall.mp (fun h ↦ pair ⟨σ,h⟩)
  have rank (g) : finrank (Alg k) (P g) = 3+1 := (geometricPlaneAction_finrank g U).trans (endpointFramePlane_finrank E.frame)
  have touch (a b) : 3 ≤ finrank (Alg k) (P a ⊓ P b : Submodule (Alg k) (Vec (Alg k) n)) := by
    have d := endpointConjugatePair_intersectionRank E indep finite two a b
    change 4 ≤ finrank (Alg k) (P a ⊓ P b : Submodule (Alg k) (Vec (Alg k) n))+1 at d
    omega
  have dim : finrank (Alg k) (endpointGaloisCore E) = 3 :=
    commonStar_intersection P rank touch id σ τ (one ▸ foreign) (one ▸ off)
  have descended := baseSpace_of_galoisStable (endpointGaloisCore E) (endpointGaloisCore_stable E)
  refine ⟨_,?_,descended⟩
  rw [←baseSpace_finrank,descended]
  exact dim

end DimensionGrowth
