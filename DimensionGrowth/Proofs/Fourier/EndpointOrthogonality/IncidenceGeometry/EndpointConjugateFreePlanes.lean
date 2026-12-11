/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointCubicZeroBlock
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugatePlanePair

/-! The sum of two conjugate free planes. The cubic is identically
zero on this sum, and the mask is translation invariant along it,
including in characteristic three. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t : ℕ}

def geometricEndpointFreePlane (E : Endpoint k n f t) : Submodule (Alg k) (Vec (Alg k) n) :=
  LinearMap.ker ((LinearMap.snd (Alg k) (Vec (Alg k) f) (Vec (Alg k) t)).comp E.frame.toLinearMap)

def endpointPlaneLaws (E : Endpoint k n f t) (U : Set (Vec (Alg k) n)) : Prop :=
  let F (z) := eval z (geometric E.F)
  (∀ u ∈ U, F u = 0) ∧ (∀ u ∈ U, ∀ z, F (z+(u+u))+F z=2*F (z+u)) ∧
    ∀ u ∈ U, ∀ z, z+u ∈ E.openSet ↔ z ∈ E.openSet

theorem geometricEndpointFreePlane_laws (E : Endpoint k n f t) : endpointPlaneLaws E (geometricEndpointFreePlane E) := by
  let F (z) := eval z (geometric E.F)
  let H (z : Vec (Alg k) n) (i : Fin f) := eval (E.frame z).2 (E.H i)
  have zero {d : ℕ} (P : Poly (Alg k) t) (hom : P.IsHomogeneous (d+1)) : eval 0 P = 0 := by
    rw [eval_zero]; exact hom.coeff_eq_zero (d := 0) (by simp)
  have shift (u : Vec (Alg k) n) (hu : u ∈ geometricEndpointFreePlane E) (z) :
      F (z+u) = F z+dot (E.frame u).1 (H z) := by
    have normal : (E.frame u).2 = 0 := hu
    change eval _ _ = eval _ _ + _
    rw [E.eqn,E.eqn,map_add]
    change ((E.frame z).1+(E.frame u).1) ⬝ᵥ (fun i ↦ eval ((E.frame z).2+(E.frame u).2) (E.H i))+
      eval ((E.frame z).2+(E.frame u).2) E.G = _
    rw [normal,add_zero,add_dotProduct]
    dsimp [H,dot,dotProduct]
    ring
  refine ⟨fun u hu ↦ ?_,fun u hu z ↦ ?_,fun u hu z ↦ ?_⟩
  · have normal : (E.frame u).2 = 0 := hu
    change eval u (geometric E.F) = 0
    rw [E.eqn,normal]
    have hzero : (fun i : Fin f ↦ eval (0 : Vec (Alg k) t) (E.H i)) = 0 := funext fun i ↦ zero _ (E.quad i)
    rw [hzero,zero _ E.cubic,add_zero]
    exact dotProduct_zero _
  · change F _ + F _ = 2*F _
    rw [shift (u+u) ((geometricEndpointFreePlane E).add_mem hu hu),shift u hu,map_add]
    change _ + (((E.frame u).1+(E.frame u).1) ⬝ᵥ H z) + _ = _
    rw [add_dotProduct]
    change F z+(dot (E.frame u).1 (H z) + dot (E.frame u).1 (H z))+F z = _
    ring
  · have normal : (E.frame u).2 = 0 := hu
    rw [E.open_eq,E.open_eq,map_add]
    change (E.frame z).2+(E.frame u).2 ∈ _ ↔ _
    rw [normal,add_zero]

theorem endpointPlaneLaws_conjugate (E : Endpoint k n f t) (U : Set (Vec (Alg k) n))
    (laws : endpointPlaneLaws E U) (σ : Alg k ≃ₐ[k] Alg k) :
    endpointPlaneLaws E (extendVec (n := n) σ.toRingHom '' U) := by
  let F (z) := eval z (geometric E.F)
  let c := extendVec (n := n) σ.toRingHom
  have fixed : MvPolynomial.map σ.toRingHom (geometric E.F) = geometric E.F := by
    rw [geometric,MvPolynomial.map_map]
    exact congrArg (fun ι ↦ MvPolynomial.map ι E.F) (RingHom.ext fun a ↦ σ.commutes a)
  have mapF (z) : F (c z) = σ (F z) := (congrArg (eval (c z)) fixed).symm.trans (MvPolynomial.map_eval ..).symm
  have onto : Function.Surjective c := fun z ↦ ⟨extendVec σ.symm.toRingHom z,funext fun i ↦ σ.apply_symm_apply (z i)⟩
  have add (x y) : c (x+y) = c x + c y := funext fun i ↦ σ.map_add (x i) (y i)
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact (mapF u).trans ((congrArg σ (laws.1 u hu)).trans σ.map_zero)
  · rintro _ ⟨u,hu,rfl⟩ z
    obtain ⟨x,rfl⟩ := onto z
    change F (c x+(c u+c u))+ F (c x) = 2*F (c x+c u)
    rw [←add,←add,←add,mapF,mapF,mapF,←map_add,show (2:Alg k) = σ 2 from (map_ofNat σ 2).symm,←map_mul,laws.2.1 u hu x]
  · rintro _ ⟨u,hu,rfl⟩ z
    obtain ⟨x,rfl⟩ := onto z
    change c x+c u ∈ E.openSet ↔ c x ∈ E.openSet
    rw [←add,E.descent,E.descent,laws.2.2 u hu x]

/-- Two free-plane laws and homogeneity of degree three force the
cubic to vanish on their span. The factor that must be invertible is
4, so no exclusion of characteristic three is needed. -/
theorem endpointSumOfFreePlanes (E : Endpoint k n f t) (U V : Submodule (Alg k) (Vec (Alg k) n))
    (uL : endpointPlaneLaws E U) (vL : endpointPlaneLaws E V) (two : (2:Alg k) ≠ 0) :
    (∀ w ∈ U ⊔ V, eval w (geometric E.F) = 0) ∧
      ∀ w ∈ U ⊔ V, ∀ x, x+w ∈ E.openSet ↔ x ∈ E.openSet := by
  let F (z) := eval z (geometric E.F)
  constructor
  · intro w hw
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hw
    have eu := uL.2.1 u hu (v+v)
    have v' := vL.2.1 v hv u
    have hom := (endpoint_geometricHomogeneous E).eval_smul (2:Alg k) (u+v)
    change F ((v+v)+(u+u)) + F (v+v) = 2*F ((v+v)+u) at eu
    change F (u+(v+v)) + F u = 2*F (u+v) at v'
    change F ((2:Alg k) • (u+v)) = _ at hom
    rw [show (2:Alg k) • (u+v) = (v+v)+(u+u) by rw [two_smul]; abel] at hom
    rw [show F (v+v) = 0 from vL.1 _ (V.add_mem hv hv),add_zero,add_comm (v+v) u,hom] at eu
    rw [show F u = 0 from uL.1 _ hu,add_zero] at v'
    have eq : (2:Alg k)^2 * F (u+v) = 0 := by linear_combination eu + 2*v'
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ two)
  · intro w hw x
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hw
    rw [←add_assoc,vL.2.2 v hv,uL.2.2 u hu]

end DimensionGrowth
