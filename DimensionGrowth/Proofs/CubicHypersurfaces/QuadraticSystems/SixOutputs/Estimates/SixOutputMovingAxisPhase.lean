/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputMovingLevels
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPresentation
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointCubicZeroBlock

/-! A conjugate singular lift of the common line direction forces the
residual cubic to restrict to an affine function on every exceptional
output line of a genuinely moving six-output presentation. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem conjugate_singularLift {k : Type} [Field k] {n f t : ℕ}
    (E : Endpoint k n f t) (li : LinearIndependent (Alg k) E.H) (g : Vec (Alg k) t)
    (σ : Alg k ≃ₐ[k] Alg k) (different : geometricPlaneAction n σ (geometricEndpointFreePlane E)≠geometricEndpointFreePlane E)
    (project : (geometricPlaneAction n σ (geometricEndpointFreePlane E)).map (endpointNormalProjection E)≤(Alg k) ∙ g) :
    ∃ w : Vec (Alg k) n,(E.frame w).2=g ∧ w∈singularCone (geometric E.F) := by
  let U := geometricEndpointFreePlane E
  let V := geometricPlaneAction n σ U
  have notLe : ¬V≤U := fun h ↦ different (Submodule.eq_of_le_of_finrank_eq h (geometricPlaneAction_finrank σ U))
  obtain ⟨y,hy,outside⟩ := not_le_iff_exists_mem_notMem.mp notLe
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (project (show endpointNormalProjection E y∈V.map _ from ⟨y,hy,rfl⟩))
  have frame : s • g=(E.frame y).2 := hs
  have ns : s≠0 := fun zero ↦ outside (show (E.frame y).2=0 by rw [←frame,zero,zero_smul])
  let w := s⁻¹ • y
  have member : w∈V := V.smul_mem _ hy
  refine ⟨w,?_,?_⟩
  · change (E.frame (s⁻¹ • y)).2=g
    rw [map_smul]
    change s⁻¹ • (E.frame y).2=g
    rw [←frame,inv_smul_smul₀ ns]
  obtain ⟨v,hv,eq⟩ := member
  rw [←eq]
  obtain ⟨zero,crit⟩ := (endpointNormalForms E li).singular_of_normalZero E.frame.toLinearMap E.eqn v hv
  refine ⟨(geometricAut_eval σ E.F v).trans ((congrArg σ zero).trans σ.map_zero),fun i ↦ ?_⟩
  have der : pderiv i (geometric E.F)=geometric (pderiv i E.F) := pderiv_map ..
  change eval (extendVec σ.toRingHom v) (pderiv i (geometric E.F))=0
  rw [der,geometricAut_eval,←der,crit,map_zero]

private theorem residual_affine_of_singularLift {k : Type} [Field k] {n f t : ℕ}
    (E : Endpoint k n f t) (li : LinearIndependent (Alg k) E.H) (w : Vec (Alg k) n)
    (sing : w∈singularCone (geometric E.F)) (g x : Vec (Alg k) t) (wg : (E.frame w).2=g)
    (flat : ∀ a : Alg k,(endpointNormalForms E li).mapValue (x+a • g)=(endpointNormalForms E li).mapValue x) :
    ∃ d : Alg k,∀ a,eval (x+a • g) E.G=eval x E.G+a*d := by
  let M := endpointNormalForms E li
  let y := E.frame.symm (0,x)
  let v := w ⬝ᵥ gradientAt (geometric E.F) y
  let c := dot (E.frame w).1 (M.mapValue x)
  have hom := endpoint_geometricHomogeneous E
  have grad : gradientAt (geometric E.F) w=0 := funext sing.2
  have val (a : Alg k) : eval (y+a • w) (geometric E.F)=eval y (geometric E.F)+a*v := by
    rw [cubicMixedAddition hom,hom.eval_smul,sing.1,mul_zero,add_zero,eval_polar_eq_dot_gradient,
      eval_polar_eq_dot_gradient,cubicGradient_smul hom,grad,smul_zero,show dot y 0=0 from dotProduct_zero _,add_zero]
    change _+(a • w) ⬝ᵥ _=_;rw [smul_dotProduct,smul_eq_mul]
  have yframe : E.frame y=(0,x) := E.frame.apply_symm_apply _
  have val0 : eval y (geometric E.F)=eval x E.G := by
    rw [E.eqn,yframe];exact (congrArg (·+eval x E.G) (zero_dotProduct _)).trans (zero_add _)
  have coord (a : Alg k) : eval (y+a • w) (geometric E.F)=a*c+eval (x+a • g) E.G := by
    rw [E.eqn,map_add,map_smul,yframe]
    change dot (0+a • (E.frame w).1) (M.mapValue (x+a • (E.frame w).2))+eval (x+a • (E.frame w).2) E.G=_
    rw [zero_add,wg,flat];change (a • _) ⬝ᵥ _+_=_
    rw [smul_dotProduct,smul_eq_mul];rfl
  refine ⟨v-c,fun a ↦ ?_⟩
  have h := val a
  rw [coord,val0] at h
  linear_combination h

/-- The rank-one axis is the projection of an actual singular vector.
The two parallel lines from the exceptional levels have affine residual
phase, even when the characteristic is three. -/
theorem sixOutput_movingAxis_residualAffine {k : Type} [Field k] {n : ℕ} (E : Endpoint k n 6 4)
    (li : LinearIndependent (Alg k) E.H) (two : (2:Alg k)≠0)
    (line : singleLine (endpointNormalForms E li).base) (gen : (endpointNormalForms E li).genericallyFinite)
    (small : ∀ y≠0,affineDim ((endpointNormalForms E li).fiber y)≤1)
    (moving : ∃ τ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction n τ (geometricEndpointFreePlane E)≠geometricEndpointFreePlane E) :
    let K := Alg k
    let M := endpointNormalForms E li
    ∃ (g : Vec K 4) (w : Vec K n) (T : Vec K 4 ≃ₗ[K] Vec K 4) (A : Vec K 7 →ₗ[K] Vec K 6) (u z : Vec K 2),
      g≠0 ∧ (E.frame w).2=g ∧ w∈singularCone (geometric E.F) ∧ (jacobian E.H g).rank=1 ∧
      eval g E.G=0 ∧ u≠0 ∧ z≠0 ∧ T (baseLineCoordinates K z)=g ∧
      (∀ x,M.mapValue (T x)=A (baseLineQuadraticValue x)) ∧
      A.ker=K ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1] ∧
      ∀ t : Vec K 4,(![t 0,t 1] : Vec K 2)∈K ∙ u → ∃ d : K,∀ a,eval (T t+a • g) E.G=eval (T t) E.G+a*d := by
  intro K M
  obtain ⟨g,T,A,u,z,ng,base,rank,_,project,nu,nz,axis,vals,ker⟩ := sixOutput_movingRankOne E li two line gen small moving
  obtain ⟨σ,diff⟩ := moving
  obtain ⟨w,wg,sw⟩ := conjugate_singularLift E li g σ diff (project σ)
  have zero : eval g E.G=0 := by
    have eq := E.eqn w
    change eval w (geometric E.F)=dot (E.frame w).1 (M.mapValue (E.frame w).2)+eval (E.frame w).2 E.G at eq
    rw [sw.1,wg,base,show dot (E.frame w).1 (0:Vec K 6)=0 from dotProduct_zero _,zero_add] at eq
    exact eq.symm
  refine ⟨g,w,T,A,u,z,ng,wg,sw,rank,zero,nu,nz,axis.symm,vals,ker,fun t ht ↦ ?_⟩
  apply residual_affine_of_singularLift E li w sw g (T t) wg
  intro a
  rw [axis,←T.map_smul,←T.map_add,vals,vals]
  simpa using SixOutputMovingLevels.parallelFibre_translate A u z ker t ht 1 a

end DimensionGrowth
