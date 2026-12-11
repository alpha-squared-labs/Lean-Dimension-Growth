/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputSimpleAxisSystem
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputQuadraticAxisDescent

/-! Galois descent of the free plane when the residual binary cubic has a
simple zero on the marked axis. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k]

private theorem singleLine_baseJacobian [IsAlgClosed k] [NeZero (2:k)] (M : NormalForms k 4 6)
    (line : singleLine M.base) (p w : Vec k 4) (hp : M.mapValue p=0) (hw : M.mapValue w=0) :
    jacobian M.outputs p *ᵥ w=0 := by
  obtain ⟨V,_,hV⟩ := normalForms_singleLine_zeroFiber M line
  have mem (x) : M.mapValue x=0 ↔ x∈V := Set.ext_iff.mp hV x
  have sum := (mem (w+p)).mpr (V.add_mem ((mem w).mp hw) ((mem p).mp hp))
  rwa [M.axis_value_add w p hp,hw,zero_add] at sum

/-- A moving conjugate would annihilate the derivative in the specified
common-zero direction. Thus the free plane descends even though the
value of the residual at the marked point vanishes. -/
theorem sixOutput_simpleAxis_freePlane_stable [NeZero (2:Alg k)] {n : ℕ}
    (E : Endpoint k n 6 4) (li : LinearIndependent (Alg k) E.H)
    (shape : sixOutputSimpleAxisSystem (endpointNormalForms E li)) (σ : Alg k ≃ₐ[k] Alg k) :
    geometricPlaneAction n σ (geometricEndpointFreePlane E)=geometricEndpointFreePlane E := by
  obtain ⟨line,gen,small,p,np,on,rank,_,w,hw,nw⟩ := shape
  by_contra moved
  exact nw (sixOutput_movingAxis_polar_vanishes E li (NeZero.ne (2:Alg k)) line gen small p np on rank
    σ moved w (singleLine_baseJacobian _ line p w on hw))

/-- The rational presentation retains the marked simple zero on the
base line, including its nonzero derivative there. -/
theorem sixOutput_simpleAxis_rationalFrame [IsGalois k (Alg k)] [NeZero (2:Alg k)] [NeZero (3:Alg k)]
    {F : Poly k 10} (hom : F.IsHomogeneous 3) (model : geomNormal F 4 6 sixOutputSimpleAxisSystem) :
    ∃ (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (H : NormalForms k 4 6),
      sixOutputSimpleAxisSystem H.geometricModel ∧
      ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual := by
  let K := Alg k
  obtain ⟨M,⟨L,onto,values⟩,shape⟩ := model
  have dims : finrank K (Vec K 10) = finrank K (Vec K 6 × Vec K 4) := by simp [finrank_prod]
  let J := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  let E : Endpoint k 10 6 4 := ⟨F,Set.univ,Set.univ,J,M.outputs,M.quadratic,M.residual,M.cubic,
    fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,values⟩
  have stable := sixOutput_simpleAxis_freePlane_stable E M.independent shape
  obtain ⟨e,H,N,S,D,read,defined,⟨B,shear⟩,form⟩ := stablePlane_rationalNormalFrameWithShear hom M J values
    (fun σ x hx ↦ show extendVec σ.toRingHom x ∈ geometricEndpointFreePlane E from
      stable σ ▸ (show extendVec σ.toRingHom x ∈ geometricPlaneAction 10 σ (geometricEndpointFreePlane E) from ⟨x,hx,rfl⟩))
  let R := H.geometricModel
  have coords (x) : R.mapValue x = D (M.mapValue (S x)) :=
    (funext fun i ↦ congrArg (eval x) (defined i).symm).trans (read x)
  obtain ⟨line,gen,small,p,np,on,rank,van,w,hw,nw⟩ := shape
  obtain ⟨line',gen',small'⟩ := M.singleLineSmallFibre_changeCoordinates R S D coords line gen small
  have base : R.mapValue (S.symm p)=0 := by rw [coords,S.apply_symm_apply,on,map_zero]
  have zero : R.mapValue (S.symm w)=0 := by rw [coords,S.apply_symm_apply,hw,map_zero]
  have pol := (quadraticAxis_shearPolar M R S D B coords shear (S.symm p) (S.symm w) base
    (singleLine_baseJacobian _ line' _ _ base zero)).2
  rw [S.apply_symm_apply,S.apply_symm_apply] at pol
  refine ⟨e,H,⟨line',gen',small',S.symm p,fun h ↦ np (S.symm.map_eq_zero_iff.mp h),base,?_,?_,
    S.symm w,zero,fun h ↦ nw (pol.symm.trans h)⟩,form⟩
  · rw [M.jacobianRank_changeCoordinates R S D coords,S.apply_symm_apply,rank]
  · change eval (S.symm p) (geometric H.residual)=0
    rw [shear,S.apply_symm_apply,on,show dot (B (S.symm p)) 0=0 from dotProduct_zero _,zero_add,van]

end DimensionGrowth
