/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointSmallBase
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual

/-! Finite projective base bounds the dimension of the normal projection
of each conjugate free plane and of the variation of the quadrics along it. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t : ℕ}

def endpointNormalProjection (E : Endpoint k n f t) : Vec (Alg k) n →ₗ[Alg k] Vec (Alg k) t :=
  (LinearMap.snd (Alg k) (Vec (Alg k) f) (Vec (Alg k) t)).comp E.frame.toLinearMap

def endpointFreeLift (E : Endpoint k n f t) : Vec (Alg k) f →ₗ[Alg k] Vec (Alg k) n :=
  E.frame.symm.toLinearMap.comp (LinearMap.inl (Alg k) (Vec (Alg k) f) (Vec (Alg k) t))

theorem endpointConjugate_projectionRank (E : Endpoint k n f t) (two : (2 : Alg k) ≠ 0)
    (indep : LinearIndependent (Alg k) E.H) (finite : (endpointNormalForms E indep).base.Finite)
    (σ : Alg k ≃ₐ[k] Alg k) :
    finrank (Alg k) ((geometricPlaneAction n σ (geometricEndpointFreePlane E)).map
      (endpointNormalProjection E)) ≤ 1 := by
  let M := endpointNormalForms E indep
  let V := geometricPlaneAction n σ (geometricEndpointFreePlane E)
  let S := V.map (endpointNormalProjection E)
  have inside : (S : Set _) ⊆ M.fiber 0 := by
    rintro _ ⟨z,hz,rfl⟩
    exact funext (endpointConjugate_normalZero E two σ z hz)
  have dim := (affineDim_mono inside).trans (affineDim_le_of_dimAtMost (normalForms_finiteBase_fibers M finite 0))
  rw [subspace_affineDim] at dim
  exact_mod_cast dim

theorem endpointFreeIntersectionRank (E : Endpoint k n f t) (V : Submodule (Alg k) (Vec (Alg k) n)) :
    finrank (Alg k) (V.comap (endpointFreeLift E)) +
      finrank (Alg k) (V.map (endpointNormalProjection E)) = finrank (Alg k) V := by
  let T := (endpointNormalProjection E).comp V.subtype
  let I := V.comap (endpointFreeLift E)
  let L : I →ₗ[Alg k] T.ker := {
    toFun := fun a ↦ ⟨⟨endpointFreeLift E a,a.property⟩,by
      change (E.frame (E.frame.symm (a.val,0))).2 = 0
      rw [E.frame.apply_symm_apply]⟩
    map_add' := fun a b ↦ by apply Subtype.ext; apply Subtype.ext; exact map_add (endpointFreeLift E) _ _
    map_smul' := fun c a ↦ by apply Subtype.ext; apply Subtype.ext; exact map_smul (endpointFreeLift E) _ _ }
  have embed : Function.Injective (endpointFreeLift E) := fun a b h ↦
    congrArg Prod.fst (E.frame.symm.injective h)
  have one : Function.Injective L := fun x y h ↦ Subtype.ext (embed (congrArg (fun z : T.ker ↦ z.val.val) h))
  have onto : Function.Surjective L := by
    rintro ⟨⟨z,hz⟩,zero⟩
    have normal : (E.frame z).2 = 0 := zero
    have ident : endpointFreeLift E (E.frame z).1 = z := by
      apply E.frame.injective
      change E.frame (E.frame.symm ((E.frame z).1,0)) = E.frame z
      rw [E.frame.apply_symm_apply]
      exact Prod.ext rfl normal.symm
    exact ⟨⟨(E.frame z).1,show endpointFreeLift E _ ∈ V by rw [ident]; exact hz⟩,
      Subtype.ext (Subtype.ext ident)⟩
  have rk := (LinearEquiv.ofBijective L ⟨one,onto⟩).finrank_eq
  have range : T.range = V.map (endpointNormalProjection E) := by
    rw [show T = (endpointNormalProjection E).comp V.subtype from rfl,LinearMap.range_comp,V.range_subtype]
  rw [show finrank (Alg k) (V.comap (endpointFreeLift E)) = finrank (Alg k) T.ker from rk,←range,add_comm]
  exact T.finrank_range_add_finrank_ker

/-- Midpoint identities in the free directions give the mixed
translation identity for any two members of the same plane. -/
theorem endpointMixedTranslation (E : Endpoint k n f t) (V : Submodule (Alg k) (Vec (Alg k) n))
    (law : endpointPlaneLaws E V) (two : (2 : Alg k) ≠ 0) (u v : Vec (Alg k) n)
    (hu : u ∈ V) (hv : v ∈ V) (x : Vec (Alg k) n) :
    eval (x+u+v) (geometric E.F)+eval x (geometric E.F) =
      eval (x+u) (geometric E.F)+eval (x+v) (geometric E.F) := by
  let c := (2:Alg k)⁻¹
  have hc : c+c = 1 := by dsimp [c]; rw [←two_mul,mul_inv_cancel₀ two]
  let a := c • (u+v)
  let b := c • (v-u)
  have double (z : Vec (Alg k) n) : c • z + c • z = z := by rw [←add_smul,hc,one_smul]
  have left := law.2.1 a (V.smul_mem c (V.add_mem hu hv)) x
  have right := law.2.1 b (V.smul_mem c (V.sub_mem hv hu)) (x+u)
  change _ + _ = 2*eval (x+a) (geometric E.F) at left
  change _ + _ = 2*eval (x+u+b) (geometric E.F) at right
  have middle : x+u+b = x+a := by
    change x+u+c • (v-u) = x+c • (u+v)
    rw [smul_sub,smul_add]
    calc
      _ = x+(c • u+c • u)+(c • v-c • u) := by rw [double]
      _ = _ := by abel
  have endpoints : x+u+(b+b) = x+v := by
    change x+u+(c • (v-u)+c • (v-u)) = _
    rw [double]; abel
  rw [middle,endpoints] at right
  change eval (x+(c • (u+v)+c • (u+v))) (geometric E.F)+_ = _ at left
  rw [double,←add_assoc,←right,add_comm (eval (x+v) (geometric E.F))] at left
  exact left

/-- In the normal projection of a conjugate plane, all output differences
lie in one subspace of dimension at most that of the projection. -/
theorem endpointConjugate_variationRank (E : Endpoint k n f t) (two : (2 : Alg k) ≠ 0)
    (σ : Alg k ≃ₐ[k] Alg k) :
    let V := geometricPlaneAction n σ (geometricEndpointFreePlane E)
    let H := fun x i ↦ eval x (E.H i)
    ∃ J : Submodule (Alg k) (Vec (Alg k) f), finrank (Alg k) J ≤ finrank (Alg k) (V.map (endpointNormalProjection E)) ∧
      ∀ p ∈ V.map (endpointNormalProjection E), ∀ x, H (x+p)-H x ∈ J := by
  intro V H
  let K := Alg k
  let I := V.comap (endpointFreeLift E)
  let e := dotProductEquiv K (Fin f)
  let J := I.dualAnnihilator.comap e.toLinearMap
  have le : finrank K J ≤ finrank K I.dualAnnihilator := by
    let L := (e.toLinearMap.comp J.subtype).codRestrict I.dualAnnihilator (fun a ↦ a.property)
    exact LinearMap.finrank_le_finrank_of_injective (f := L) (fun x y h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)))
  have dV := (geometricPlaneAction_finrank σ (geometricEndpointFreePlane E)).trans (endpointFramePlane_finrank E.frame)
  have split := endpointFreeIntersectionRank E V
  have dI := Subspace.finrank_add_finrank_dualAnnihilator_eq I
  rw [finrank_fin_fun] at dI
  change finrank K I + finrank K (V.map (endpointNormalProjection E)) = finrank K V at split
  change finrank K V = f at dV
  change finrank K I + finrank K I.dualAnnihilator = f at dI
  have bound : finrank K J ≤ finrank K (V.map (endpointNormalProjection E)) := by omega
  refine ⟨J,bound,?_⟩
  rintro p ⟨v,hv,rfl⟩ x
  change e (H (x+endpointNormalProjection E v)-H x) ∈ I.dualAnnihilator
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro a ha
  let z := E.frame.symm (0,x)
  have shift (y : Vec K n) : eval (y+endpointFreeLift E a) (geometric E.F) =
      eval y (geometric E.F)+dot a (H (E.frame y).2) := by
    rw [E.eqn,E.eqn,map_add,show E.frame (endpointFreeLift E a) = (a,0) from E.frame.apply_symm_apply _]
    change ((E.frame y).1+a) ⬝ᵥ H ((E.frame y).2+0)+eval ((E.frame y).2+0) E.G = _
    rw [add_zero,add_dotProduct]
    exact add_right_comm ((E.frame y).1 ⬝ᵥ H (E.frame y).2) (a ⬝ᵥ H (E.frame y).2) _
  have law : endpointPlaneLaws E V := endpointPlaneLaws_conjugate E _ (geometricEndpointFreePlane_laws E) σ
  have mix := endpointMixedTranslation E V law two v (endpointFreeLift E a) hv ha z
  rw [shift,shift] at mix
  have equal : dot a (H (E.frame (z+v)).2) = dot a (H (E.frame z).2) := by linear_combination mix
  rw [map_add,E.frame.apply_symm_apply] at equal
  change dotProduct (H (_+_)-H _) a = 0
  rw [sub_dotProduct,dotProduct_comm _ a,dotProduct_comm _ a,sub_eq_zero]
  exact equal

/-- A finite projective base forces the variation of a conjugate plane
into a single output line. -/
theorem endpointConjugate_outputRank (E : Endpoint k n f t) (two : (2 : Alg k) ≠ 0)
    (indep : LinearIndependent (Alg k) E.H) (finite : (endpointNormalForms E indep).base.Finite)
    (σ : Alg k ≃ₐ[k] Alg k) :
    let V := geometricPlaneAction n σ (geometricEndpointFreePlane E)
    let H := (endpointNormalForms E indep).mapValue
    ∃ J : Submodule (Alg k) (Vec (Alg k) f), finrank (Alg k) J ≤ 1 ∧
      ∀ p ∈ V.map (endpointNormalProjection E), ∀ x, H (x+p)-H x ∈ J := by
  obtain ⟨J,rank,variation⟩ := endpointConjugate_variationRank E two σ
  exact ⟨J,rank.trans (endpointConjugate_projectionRank E two indep finite σ),variation⟩

end DimensionGrowth
