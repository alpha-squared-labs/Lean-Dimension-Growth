/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointReducedPhaseBounds

/-! Descent of the actual `Claim.nonsplitOrthogonality` incidence phase when its adapted frame is
defined over the residue field. No choice of defining equations for the
open set, the quadrics, or the residual cubic is needed. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.Endpoint

variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)

theorem frameSymm_ground (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t)) (over : endpointFrameOver E e)
    (a : Vec k f) (x : Vec k t) :
    E.frame.symm (extendVec (algebraMap k (Alg k)) a, extendVec (algebraMap k (Alg k)) x) =
      extendVec (algebraMap k (Alg k)) (e.symm (a,x)) := by
  apply E.frame.injective
  rw [E.frame.apply_symm_apply,over,e.apply_symm_apply]

private theorem galois_linearMap {s : ℕ} (L : Vec (Alg k) s →ₗ[Alg k] Vec (Alg k) n)
    (σ : Alg k ≃ₐ[k] Alg k) (basis : ∀ i, extendVec σ.toRingHom (L (Pi.single i 1)) = L (Pi.single i 1))
    (x : Vec (Alg k) s) : extendVec σ.toRingHom (L x) = L (extendVec σ.toRingHom x) := by
  have expand (y : Vec (Alg k) s) : L y = ∑ i, y i • L (Pi.single i 1) := by
    have base : (∑ i, y i • Pi.single i (1 : Alg k)) = y := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    simpa only [map_sum,map_smul] using (congrArg L base).symm
  rw [expand x,expand (extendVec σ.toRingHom x)]
  funext j
  change σ ((∑ i, x i • L (Pi.single i 1)) j) = _
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (σ (x i) * ·) (congrFun (basis i) j)

theorem frameSymm_galois (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t)) (over : endpointFrameOver E e)
    (σ : Alg k ≃ₐ[k] Alg k) (a : Vec (Alg k) f) (x : Vec (Alg k) t) :
    extendVec σ.toRingHom (E.frame.symm (a,x)) =
      E.frame.symm (extendVec σ.toRingHom a,extendVec σ.toRingHom x) := by
  let K := Alg k
  let ι := algebraMap k K
  let A := E.frame.symm.toLinearMap.comp (LinearMap.inl K (Vec K f) (Vec K t))
  let T := E.frame.symm.toLinearMap.comp (LinearMap.inr K (Vec K f) (Vec K t))
  have axis {m : ℕ} (i : Fin m) : extendVec ι (Pi.single i (1:k)) = Pi.single i 1 := by
    funext j; simp [extendVec,Pi.single_apply,apply_ite]
  have zero {m : ℕ} : extendVec ι (0 : Vec k m) = 0 := by funext i; simp [extendVec]
  have fixed (v : Vec k n) : extendVec σ.toRingHom (extendVec ι v) = extendVec ι v :=
    funext fun i ↦ σ.commutes (v i)
  have left (i : Fin f) : extendVec σ.toRingHom (A (Pi.single i 1)) = A (Pi.single i 1) := by
    have h := E.frameSymm_ground e over (Pi.single i 1) 0
    change E.frame.symm (extendVec ι _, extendVec ι _) = _ at h
    rw [axis,zero] at h
    change extendVec σ.toRingHom (E.frame.symm (Pi.single i 1,0)) = E.frame.symm (Pi.single i 1,0)
    rw [h]; exact fixed _
  have right (i : Fin t) : extendVec σ.toRingHom (T (Pi.single i 1)) = T (Pi.single i 1) := by
    have h := E.frameSymm_ground e over 0 (Pi.single i 1)
    change E.frame.symm (extendVec ι _, extendVec ι _) = _ at h
    rw [zero,axis] at h
    change extendVec σ.toRingHom (E.frame.symm (0,Pi.single i 1)) = E.frame.symm (0,Pi.single i 1)
    rw [h]; exact fixed _
  have split (v w) : E.frame.symm (v,w) = A v + T w := by
    change E.frame.symm (v,w) = E.frame.symm (v,0) + E.frame.symm (0,w)
    rw [←map_add]; simp
  rw [split,split,←galois_linearMap A σ left,←galois_linearMap T σ right]
  exact funext fun j ↦ map_add σ _ _

theorem scalarLift_galois (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t)) (over : endpointFrameOver E e)
    (σ : Alg k ≃ₐ[k] Alg k) (a : Vec (Alg k) f) (z : Vec (Alg k) (t+2)) :
    E.scalarLift (extendVec σ.toRingHom a) (extendVec σ.toRingHom z) =
      extendVec σ.toRingHom (E.scalarLift a z) := by
  funext i
  cases i using Fin.addCases with
  | left j => simp [scalarLift,extendVec,back]
  | right j =>
    change (Fin.append _ (E.frame.symm (extendVec σ.toRingHom a,extendVec σ.toRingHom (front z)))) (j.natAdd 2) =
      σ ((Fin.append (back z) (E.frame.symm (a,front z))) (j.natAdd 2))
    rw [Fin.append_right,Fin.append_right]
    exact (congrFun (E.frameSymm_galois e over σ a (front z)) j).symm

theorem reduced_iff_constantSlice (h l : Vec k n) (pair : Bool) (z : Vec (Alg k) (t+2)) :
    z ∈ (E.reduced h l pair).domain 0 ↔
      E.scalarLift 0 z ∈ (E.originalScalarPhase h l pair).domain 0 ∧
      ∀ a, (E.originalScalarPhase h l pair).value 0 (E.scalarLift a z) =
        (E.originalScalarPhase h l pair).value 0 (E.scalarLift 0 z) := by
  rw [E.reduced_domain_coefficient]
  apply and_congr_right fun _ ↦ ?_
  simp_rw [E.scalarLift_value,add_left_inj]
  change _ ↔ ∀ a, a ⬝ᵥ _ = 0 ⬝ᵥ _
  rw [zero_dotProduct]
  exact ⟨fun h a ↦ by rw [h,dotProduct_zero],
    fun all ↦ funext fun i ↦ (single_one_dotProduct i _).symm.trans (all (Pi.single i 1))⟩

theorem reduced_definedOver (h l : Vec k n) (pair : Bool)
    (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t)) (over : endpointFrameOver E e) :
    (E.reduced h l pair).definedOver := by
  let A := E.originalScalarPhase h l pair
  let R := E.reduced h l pair
  have desc := E.originalScalarPhase_definedOver h l pair
  have map0 (σ : Alg k ≃ₐ[k] Alg k) {m : ℕ} : extendVec σ.toRingHom (0 : Vec (Alg k) m) = 0 := by
    funext i; exact map_zero σ
  have fibre {z} (mem : E.scalarLift 0 z ∈ A.domain 0) (a) : E.scalarLift a z ∈ A.domain 0 :=
    (E.scalarLift_domain h l pair a z).mpr ((E.scalarLift_domain h l pair 0 z).mp mem)
  have val (σ : Alg k ≃ₐ[k] Alg k) {z} (mem : E.scalarLift 0 z ∈ A.domain 0) (a) :
      A.value 0 (E.scalarLift (extendVec σ.toRingHom a) (extendVec σ.toRingHom z)) = σ (A.value 0 (E.scalarLift a z)) := by
    rw [E.scalarLift_galois e over]
    exact ((desc σ 0 _).2 (fibre mem a)).1
  have forward (σ : Alg k ≃ₐ[k] Alg k) (z) (hz : z ∈ R.domain 0) : extendVec σ.toRingHom z ∈ R.domain 0 := by
    obtain ⟨mem,const⟩ := (E.reduced_iff_constantSlice h l pair z).mp hz
    apply (E.reduced_iff_constantSlice h l pair _).mpr
    have base := (desc σ 0 _).1.mpr mem
    rw [←E.scalarLift_galois e over] at base
    simp only [map0] at base
    refine ⟨base,fun a ↦ ?_⟩
    let a' := extendVec σ.symm.toRingHom a
    have inv : extendVec σ.toRingHom a' = a := funext fun i ↦ σ.apply_symm_apply _
    have eq := (val σ mem a').trans ((congrArg σ (const a')).trans (val σ mem 0).symm)
    rwa [inv,map0] at eq
  intro σ param z
  rw [Subsingleton.elim param (0 : Vec (Alg k) 0),map0]
  constructor
  · refine ⟨fun hz ↦ ?_,forward σ z⟩
    have hz' := forward σ.symm _ hz
    exact (show extendVec σ.symm.toRingHom (extendVec σ.toRingHom z) = z from
      funext fun i ↦ σ.symm_apply_apply _) ▸ hz'
  · intro hz
    refine ⟨?_,(map_one σ).symm⟩
    have mem := ((E.reduced_iff_constantSlice h l pair z).mp hz).1
    have eq := val σ mem 0
    rw [map0] at eq
    simpa only [A,E.scalarLift_value,dot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add] using eq

end DimensionGrowth.Endpoint
