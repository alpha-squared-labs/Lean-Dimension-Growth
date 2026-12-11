/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputQuadraticAxisSystem
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputCubicAxisDescent
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputMovingAxisPhase
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldConeSingularLifts
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilIsotropicComponent
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineRationalFrames

/-! Descent of a marked quadratic coefficient on the exceptional lines. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- The increment off a base vector is exactly the differential at that
base vector, applied to the other endpoint. -/
theorem NormalForms.axis_value_add [NeZero (2:k)] {t f : ℕ}
    (M : NormalForms k t f) (x p : Vec k t) (on : M.mapValue p = 0) :
    M.mapValue (x+p) = M.mapValue x + jacobian M.outputs p *ᵥ x := by
  funext i
  change eval (x+p) (M.outputs i) = eval x (M.outputs i) + (jacobian M.outputs p).row i ⬝ᵥ x
  rw [quadric_normalIncrement (M.quadratic i),M.jacobian_quadric_row,
    show eval p (M.outputs i) = 0 from congrFun on i,add_zero]

/-- A linear change of free coordinates contributes an affine function
along every line of constant output. Its second difference vanishes. -/
theorem quadraticAxis_shearPolar [NeZero (2:k)] [NeZero (3:k)] {t f : ℕ}
    (M N : NormalForms k t f) (S : Vec k t ≃ₗ[k] Vec k t) (D : Vec k f ≃ₗ[k] Vec k f)
    (B : Vec k t →ₗ[k] Vec k f) (coords : ∀ x, N.mapValue x = D (M.mapValue (S x)))
    (shear : ∀ x, eval x N.residual = dot (B x) (M.mapValue (S x)) + eval (S x) M.residual)
    (p x : Vec k t) (on : N.mapValue p = 0) (ker : jacobian N.outputs p *ᵥ x = 0) :
    jacobian M.outputs (S p) *ᵥ S x = 0 ∧
      x ⬝ᵥ gradientAt N.residual p = S x ⬝ᵥ gradientAt M.residual (S p) := by
  have base : M.mapValue (S p) = 0 := D.map_eq_zero_iff.mp ((coords p).symm.trans on)
  have plus : N.mapValue (x+p) = N.mapValue x := by rw [N.axis_value_add x p on,ker,add_zero]
  have flat : M.mapValue (S x+S p) = M.mapValue (S x) :=
    D.injective (by simpa only [map_add] using ((coords _).symm.trans (plus.trans (coords _))))
  have orig : jacobian M.outputs (S p) *ᵥ S x = 0 := by
    rw [M.axis_value_add (S x) (S p) base] at flat
    exact add_left_cancel (flat.trans (add_zero _).symm)
  have minus : M.mapValue (S x-S p) = M.mapValue (S x) := by
    have h := M.axis_value_add (-(S x)) (S p) base
    rw [mulVec_neg,orig,neg_zero,add_zero] at h
    have even (v : Vec k t) : M.mapValue (-v) = M.mapValue v := funext fun i ↦ by
      change eval (-v) (M.outputs i) = eval v (M.outputs i)
      simpa using (M.quadratic i).eval_smul (-1:k) v
    rwa [show -(S x)+S p = -(S x-S p) by abel,even,even] at h
  refine ⟨orig,mul_left_cancel₀ (NeZero.ne (2:k)) ?_⟩
  have h := cubic_evenDifference N.cubic x p
  have h' := cubic_evenDifference M.cubic (S x) (S p)
  simp only [eval_polar_eq_dot_gradient] at h h'
  have dz {a : ℕ} (v w : Vec k a) : dot v w = v ⬝ᵥ w := rfl
  simp only [shear,map_add,map_sub,flat,minus,dz,add_dotProduct,sub_dotProduct] at h
  simp only [dz] at h'
  linear_combination h' - h

/-- When a conjugate of the free plane moves, the residual polar is
zero on the whole kernel of the differential at the marked point. -/
theorem sixOutput_movingAxis_polar_vanishes {n : ℕ}
    (E : Endpoint k n 6 4) (li : LinearIndependent (Alg k) E.H) (two : (2:Alg k) ≠ 0)
    (line : singleLine (endpointNormalForms E li).base) (gen : (endpointNormalForms E li).genericallyFinite)
    (small : ∀ y ≠ 0, affineDim ((endpointNormalForms E li).fiber y) ≤ 1)
    (p : Vec (Alg k) 4) (np : p ≠ 0) (on : (endpointNormalForms E li).mapValue p = 0)
    (rank : (jacobian E.H p).rank = 1) (σ : Alg k ≃ₐ[k] Alg k)
    (moved : geometricPlaneAction n σ (geometricEndpointFreePlane E) ≠ geometricEndpointFreePlane E)
    (x : Vec (Alg k) 4) (jx : jacobian E.H p *ᵥ x = 0) : x ⬝ᵥ gradientAt E.G p = 0 := by
  let M := endpointNormalForms E li
  obtain ⟨g,_,_,_,_,_,_,_,unique,project,_⟩ :=
    sixOutput_movingRankOne E li two line gen small ⟨σ,moved⟩
  obtain ⟨s,eq⟩ := Submodule.mem_span_singleton.mp (unique p rank.le)
  have ns : s ≠ 0 := fun h ↦ np (by simpa [h] using eq.symm)
  have axis : (Alg k) ∙ g ≤ (Alg k) ∙ p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨s⁻¹,by rw [←eq,inv_smul_smul₀ ns]⟩
  obtain ⟨w,over,sing⟩ := conjugate_singularLift E li p σ moved ((project σ).trans axis)
  let v := E.frame.symm (0,x)
  have coord : (E.frame v).2 = x := congrArg Prod.snd (E.frame.apply_symm_apply _)
  have h := normalModel_basePolar M E.frame.toLinearMap E.eqn w v (by simpa only [LinearEquiv.coe_toLinearMap,over] using on)
  have grad : gradientAt (geometric E.F) w = 0 := funext sing.2
  have row (i) : x ⬝ᵥ gradientAt (M.outputs i) p = 0 := (dotProduct_comm ..).trans (congrFun jx i)
  have dz {a : ℕ} (v z : Vec (Alg k) a) : dot v z = v ⬝ᵥ z := rfl
  simp only [LinearEquiv.coe_toLinearMap,over,coord,eval_polar_eq_dot_gradient,dz,grad,dotProduct_zero,row,
    mul_zero,Finset.sum_const_zero,zero_add] at h
  exact h.symm

/-- A singular lift would make the residual gradient vanish on the
three-dimensional Jacobian kernel. The zero fibre is only a plane. -/
theorem sixOutput_quadraticAxis_freePlane_stable {n : ℕ}
    (E : Endpoint k n 6 4) (li : LinearIndependent (Alg k) E.H) (two : (2:Alg k) ≠ 0)
    (shape : sixOutputQuadraticAxisSystem (endpointNormalForms E li)) (σ : Alg k ≃ₐ[k] Alg k) :
    geometricPlaneAction n σ (geometricEndpointFreePlane E) = geometricEndpointFreePlane E := by
  let M := endpointNormalForms E li
  obtain ⟨line,gen,small,p,np,on,rank,polar⟩ := shape
  by_contra moved
  obtain ⟨U,dim,fibre⟩ := normalForms_singleLine_zeroFiber M line
  let J := (jacobian M.outputs p).mulVecLin
  have incl : J.ker ≤ U := by
    intro x hx
    have jx : jacobian M.outputs p *ᵥ x = 0 := hx
    change x ∈ (U : Set (Vec (Alg k) 4))
    rw [←fibre]
    exact polar x jx (sixOutput_movingAxis_polar_vanishes E li two line gen small p np on rank σ moved x jx)
  have cap := Submodule.finrank_mono incl
  rw [dim] at cap
  have dims := J.finrank_range_add_finrank_ker
  rw [show finrank (Alg k) J.range = 1 from (finrank_range_mulVecLin _).trans rank,
    finrank_pi, Fintype.card_fin] at dims
  omega

/-- A rational splitting retains the marked polar condition, including
when its complement changes the residual cubic by a linear shear. -/
theorem sixOutput_quadraticAxis_rationalFrame [IsGalois k (Alg k)]
    [NeZero (2:Alg k)] [NeZero (3:Alg k)] {F : Poly k 10} (hom : F.IsHomogeneous 3)
    (model : geomNormal F 4 6 sixOutputQuadraticAxisSystem) :
    ∃ (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (H : NormalForms k 4 6),
      sixOutputQuadraticAxisSystem H.geometricModel ∧
        ∀ a x, eval (e.symm (a,x)) F = dot a (H.mapValue x) + eval x H.residual := by
  let K := Alg k
  obtain ⟨M,⟨L,onto,values⟩,shape⟩ := model
  have dims : finrank K (Vec K 10) = finrank K (Vec K 6 × Vec K 4) := by simp [finrank_prod]
  let J := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  let E : Endpoint k 10 6 4 := ⟨F,Set.univ,Set.univ,J,M.outputs,M.quadratic,M.residual,M.cubic,
    fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,values⟩
  have stable := sixOutput_quadraticAxis_freePlane_stable E M.independent (NeZero.ne (2:K)) shape
  obtain ⟨e,H,N,S,D,read,defined,⟨B,shear⟩,form⟩ := stablePlane_rationalNormalFrameWithShear hom M J values
    (fun σ x hx ↦ show extendVec σ.toRingHom x ∈ geometricEndpointFreePlane E from
      stable σ ▸ (show extendVec σ.toRingHom x ∈ geometricPlaneAction 10 σ (geometricEndpointFreePlane E) from ⟨x,hx,rfl⟩))
  let R := H.geometricModel
  have coords (x) : R.mapValue x = D (M.mapValue (S x)) :=
    (funext fun i ↦ congrArg (eval x) (defined i).symm).trans (read x)
  obtain ⟨line,gen,small,p,np,on,rank,polar⟩ := shape
  obtain ⟨line',gen',small'⟩ := M.singleLineSmallFibre_changeCoordinates R S D coords line gen small
  have base : R.mapValue (S.symm p) = 0 := by rw [coords,S.apply_symm_apply,on,map_zero]
  refine ⟨e,H,⟨line',gen',small',S.symm p,fun h ↦ np (S.symm.map_eq_zero_iff.mp h),base,?_,?_⟩,form⟩
  · rw [M.jacobianRank_changeCoordinates R S D coords,S.apply_symm_apply,rank]
  · intro x jx deriv
    obtain ⟨ker,eq⟩ := quadraticAxis_shearPolar M R S D B coords shear (S.symm p) x base jx
    rw [S.apply_symm_apply] at ker eq
    rw [coords,polar _ ker (eq.symm.trans deriv),map_zero]

end DimensionGrowth
