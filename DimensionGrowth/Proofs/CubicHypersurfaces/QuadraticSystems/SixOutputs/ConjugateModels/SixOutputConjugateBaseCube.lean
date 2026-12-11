/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputTripleAxisReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputDoubleAxisDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import Mathlib.LinearAlgebra.Unimodular

/-! On the eight-dimensional preimage of the base line, the cubic is a
scalar times the cube of one linear functional. Every zero on that
space acts by translations preserving its restriction. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

theorem sixOutput_tripleAxis_baseCube {k : Type} [Field k] [IsAlgClosed k]
    (M : NormalForms k 4 6) (shape : sixOutputTripleAxisSystem M)
    (V : Submodule k (Vec k 4)) (dim : finrank k V=2)
    (base : ∀ x,M.mapValue x=0 ↔ x∈V) :
    ∃ (l : V →ₗ[k] k) (c : k),∀ x : V,eval (x : Vec k 4) M.residual=c*(l x)^3 := by
  have zero := shape.1.1
  obtain ⟨p,np,on,rk⟩ := zero.2.2.2.2.1
  let v : V := ⟨p,(base _).mp on⟩
  have nv : v≠0 := fun h ↦ np (congrArg Subtype.val h)
  obtain ⟨e,first⟩ := Module.IsUnimodular.exists_basis_zero_eq dim
    (Module.isUnimodular_iff.mpr (Module.Projective.exists_dual_eq_one k nv))
  let w := (e 1 : Vec k 4)
  refine ⟨e.coord 1,eval w M.residual,?_⟩
  intro x
  have rep := congrArg (fun t : V ↦ (t : Vec k 4)) (e.sum_repr x)
  rw [Fin.sum_univ_two,first] at rep
  change e.repr x 0 • p + e.repr x 1 • w=(x : Vec k 4) at rep
  rw [←rep,shape.2 p np on rk w ((base _).mpr (e 1).property)]
  exact mul_comm ..

/-- The plane of common zeros in the original ten coordinates descends
even for a genuinely moving conjugate free plane. Its cubic is invariant
under translation by every one of its ground-field zeros. -/
theorem sixOutput_conjugate_baseTranslations {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:Alg k)]
    (E : Endpoint k 10 6 4) (li : LinearIndependent (Alg k) E.H)
    (shape : sixOutputTripleAxisSystem (endpointNormalForms E li))
    (moving : ∃ σ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction 10 σ (geometricEndpointFreePlane E)≠geometricEndpointFreePlane E) :
    ∃ W : Submodule k (Vec k 10),finrank k W=8 ∧
      (∀ x,x∈W ↔ (endpointNormalForms E li).mapValue (E.frame (extendVec (algebraMap k (Alg k)) x)).2=0) ∧
      ∀ x∈W,∀ y∈W,eval y E.F=0 → eval (x+y) E.F=eval x E.F := by
  let K := Alg k
  let φ := algebraMap k K
  let M := endpointNormalForms E li
  obtain ⟨V,dim,equal⟩ := normalForms_singleLine_zeroFiber M shape.1.1.1
  have base (x) : M.mapValue x=0 ↔ x∈V := Set.ext_iff.mp equal x
  let N := endpointNormalProjection E
  let U := V.comap N
  let W := planeFieldPoints k U
  have desc : baseSpace W=U := baseSpace_of_galoisStable U (fun σ ↦
    congrArg (fun T : Submodule K (Vec K 10) ↦ (T : Set (Vec K 10)))
      (sixOutput_movingBasePlane_stable E li shape.1.1.2.1 moving V dim base σ))
  have onto : Function.Surjective N := fun z ↦ ⟨E.frame.symm (0,z),congrArg Prod.snd (E.frame.apply_symm_apply _)⟩
  have d := quotientComap_finrank N onto V
  change finrank K V+finrank K N.ker=finrank K U at d
  rw [dim,show finrank K N.ker=6 from endpointFramePlane_finrank E.frame] at d
  have body (x) : x∈W ↔ M.mapValue (N (extendVec φ x))=0 := (base _).symm
  refine ⟨W,(baseSpace_finrank W).symm.trans (desc ▸ d.symm),body,?_⟩
  obtain ⟨l,c,cube⟩ := sixOutput_tripleAxis_baseCube M shape V dim base
  let n (x : W) : V := ⟨N (extendVec φ x.val),x.property⟩
  have read (x : W) : φ (eval (x : Vec k 10) E.F)=c*(l (n x))^3 := by
    rw [MvPolynomial.map_eval]
    change eval (extendVec φ x.val) (geometric E.F)=_
    rw [E.eqn]
    change dot (E.frame (extendVec φ x.val)).1 (M.mapValue (n x))+eval (n x).val M.residual=_
    rw [show M.mapValue (n x)=0 from (body _).mp x.property,cube]
    simp [dot]
  intro x hx y hy van
  let a : W := ⟨x,hx⟩
  let b : W := ⟨y,hy⟩
  have add : n (a+b)=n a+n b := by
    apply Subtype.ext
    change N (extendVec φ (x+y))=N (extendVec φ x)+N (extendVec φ y)
    rw [←map_add]
    exact congrArg N (funext fun i ↦ φ.map_add (x i) (y i))
  have h := read b
  change φ (eval y E.F)=_ at h
  rw [van,map_zero] at h
  apply φ.injective
  change φ (eval ((a+b : W) : Vec k 10) E.F)=φ (eval (a : Vec k 10) E.F)
  rw [read,read,add,map_add]
  rcases mul_eq_zero.mp h.symm with hc|hb
  · simp [hc]
  · rw [eq_zero_of_pow_eq_zero hb,add_zero]

end DimensionGrowth
