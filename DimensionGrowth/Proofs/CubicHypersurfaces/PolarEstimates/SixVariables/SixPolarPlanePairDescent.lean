/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarPlanePairGeometry
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.GeometricSixPlanePair
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois

/-! The complete geometric family of singular six-planes descends as an
unordered pair. Its intersection and sum are ground-field subspaces. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [NeZero (2:Alg k)]

/-- All ground-field automorphisms permute the marked planes. In
particular this holds for the Frobenius of a finite ground field. -/
theorem sixPolar_planePair_galoisAction (E : Endpoint k 10 6 4) (indep : LinearIndependent (Alg k) E.H)
    (gen : (endpointNormalForms E indep).genericallyFinite)
    (V : Submodule (Alg k) (Vec (Alg k) 10)) (sv : (V:Set _)⊆singularCone (geometric E.F))
    (ri : finrank (Alg k) (geometricEndpointFreePlane E⊓V : Submodule (Alg k) _)=5)
    (rd : finrank (Alg k) (geometricEndpointFreePlane E⊔V : Submodule (Alg k) _)=7) :
    let U := geometricEndpointFreePlane E
    ∀ σ : Alg k ≃ₐ[k] Alg k,let a := geometricPlaneAction 10 σ
      (a U=U ∧ a V=V) ∨ (a U=V ∧ a V=U) := by
  intro U σ a
  let K := Alg k
  let S := {W : Submodule K (Vec K 10) | finrank K W=6 ∧ (W:Set _)⊆singularCone (geometric E.F)}
  have pair : S={U,V} := sixPolar_singularPlanes_eq_pair E indep gen V sv ri rd
  have action (W) (h : W∈S) : a W=U ∨ a W=V := by
    have mem : a W∈S := by
      refine ⟨(geometricPlaneAction_finrank σ W).trans h.1,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨zero,ds⟩ := h.2 hx
      refine ⟨(geometricAut_eval σ E.F x).trans ((congrArg σ zero).trans σ.map_zero),fun i ↦ ?_⟩
      have der : pderiv i (geometric E.F)=geometric (pderiv i E.F) := pderiv_map ..
      change eval (extendVec σ.toRingHom x) (pderiv i (geometric E.F))=0
      rw [der,geometricAut_eval,←der,ds,map_zero]
    exact (pair ▸ mem : a W∈({U,V}:Set _))
  have distinct : U≠V := by
    intro eq
    change finrank (Alg k) (U⊔V : Submodule (Alg k) _)=7 at rd
    rw [←eq,sup_idem,show finrank (Alg k) U=6 from endpointFramePlane_finrank E.frame] at rd
    contradiction
  have ne := a.injective.ne distinct
  rcases action U (pair ▸ Set.mem_insert U _) with u|u <;>
    rcases action V (pair ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)) with v|v
  · exact (ne (u.trans v.symm)).elim
  · exact Or.inl ⟨u,v⟩
  · exact Or.inr ⟨u,v⟩
  · exact (ne (u.trans v.symm)).elim

/-- The marked five-plane and seven-plane are scalar extensions of
their own rational points, for both Frobenius permutations. -/
theorem sixPolar_planePair_descend [IsGalois k (Alg k)]
    (E : Endpoint k 10 6 4) (indep : LinearIndependent (Alg k) E.H)
    (gen : (endpointNormalForms E indep).genericallyFinite)
    (V : Submodule (Alg k) (Vec (Alg k) 10)) (sv : (V:Set _)⊆singularCone (geometric E.F))
    (ri : finrank (Alg k) (geometricEndpointFreePlane E⊓V : Submodule (Alg k) _)=5)
    (rd : finrank (Alg k) (geometricEndpointFreePlane E⊔V : Submodule (Alg k) _)=7) :
    let U := geometricEndpointFreePlane E
    baseSpace (planeFieldPoints k (U⊓V))=U⊓V ∧ baseSpace (planeFieldPoints k (U⊔V))=U⊔V := by
  intro U
  let a := geometricPlaneAction (K:=k) 10
  have both := sixPolar_planePair_galoisAction E indep gen V sv ri rd
  constructor
  · apply baseSpace_of_galoisStable
    intro σ
    apply congrArg (fun P : Submodule (Alg k) (Vec (Alg k) 10) ↦ (P:Set (Vec (Alg k) 10)))
      (a₁:=a σ (U⊓V)) (a₂:=U⊓V)
    rw [(a σ).map_inf]
    rcases both σ with ⟨u,v⟩|⟨u,v⟩ <;> simp only [a,U,u,v,inf_comm]
  · apply baseSpace_of_galoisStable
    intro σ
    apply congrArg (fun P : Submodule (Alg k) (Vec (Alg k) 10) ↦ (P:Set (Vec (Alg k) 10)))
      (a₁:=a σ (U⊔V)) (a₂:=U⊔V)
    rw [(a σ).map_sup]
    rcases both σ with ⟨u,v⟩|⟨u,v⟩ <;> simp only [a,U,u,v,sup_comm]

end DimensionGrowth
