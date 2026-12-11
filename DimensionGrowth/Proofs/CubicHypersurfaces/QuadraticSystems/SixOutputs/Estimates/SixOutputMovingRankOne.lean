/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineUnramifiedBaseDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputMovingNormBlock
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineQuotientFibres
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineDifferential
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.SixConjugateNormalLine
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals

/-! The one rank-one base direction and the decomposable mixed tensor
omitted by a genuinely moving six-output system. -/
public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

/-- Invertible changes of the source and output coordinates preserve the
rank of the quadratic differential at corresponding points. -/
theorem NormalForms.jacobianRank_changeCoordinates {k : Type} [Field k] [NeZero (2:k)] {s f : ℕ}
    (M N : NormalForms k s f) (S : Vec k s ≃ₗ[k] Vec k s) (D : Vec k f ≃ₗ[k] Vec k f)
    (values : ∀ x, N.mapValue x = D (M.mapValue (S x))) (p : Vec k s) :
    (jacobian N.outputs p).rank = (jacobian M.outputs (S p)).rank := by
  have jac : (jacobian N.outputs p).mulVecLin =
      D.toLinearMap.comp ((jacobian M.outputs (S p)).mulVecLin.comp S.toLinearMap) := by
    apply LinearMap.ext
    intro x
    apply smul_right_injective _ (NeZero.ne (2:k))
    have chord := N.quadraticValue_chord p x
    have original := congrArg D (M.quadraticValue_chord (S p) (S x))
    simp only [map_sub,map_smul] at original
    rw [values,values,map_add,map_sub,original] at chord
    exact chord.symm
  rw [←finrank_range_mulVecLin,jac,LinearMap.range_comp,D.finrank_map_eq,
    LinearMap.range_comp_of_range_eq_top _ S.range,finrank_range_mulVecLin]

/-- In the geometric normal coordinates all low-rank directions are on
one ray. In coordinates adapted to the base the forgotten output is
exactly one decomposable mixed tensor, with zero pure-square part. -/
theorem sixOutput_movingRankOne {k : Type} [Field k] {n : ℕ} (E : Endpoint k n 6 4)
    (li : LinearIndependent (Alg k) E.H) (two : (2:Alg k)≠0)
    (line : singleLine (endpointNormalForms E li).base) (gen : (endpointNormalForms E li).genericallyFinite)
    (small : ∀ y≠0,affineDim ((endpointNormalForms E li).fiber y)≤1)
    (moving : ∃ τ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction n τ (geometricEndpointFreePlane E)≠geometricEndpointFreePlane E) :
    let K := Alg k
    let M := endpointNormalForms E li
    ∃ (p : Vec K 4) (T : Vec K 4 ≃ₗ[K] Vec K 4) (A : Vec K 7 →ₗ[K] Vec K 6) (x z : Vec K 2),
      p≠0 ∧ M.mapValue p=0 ∧ (jacobian E.H p).rank=1 ∧
      (∀ q : Vec K 4,(jacobian E.H q).rank≤1 → q∈K ∙ p) ∧
      (∀ τ : K ≃ₐ[k] K,(geometricPlaneAction n τ (geometricEndpointFreePlane E)).map (endpointNormalProjection E)≤K ∙ p) ∧
      x≠0 ∧ z≠0 ∧ p=T (baseLineCoordinates K z) ∧ (∀ t,M.mapValue (T t)=A (baseLineQuadraticValue t)) ∧
      A.ker=K ∙ ![0,0,0,x 0*z 0,x 0*z 1,x 1*z 0,x 1*z 1] := by
  intro K M
  let : NeZero (2:K) := ⟨two⟩
  obtain ⟨σ,diff⟩ := moving
  obtain ⟨p,np,on,one⟩ := singleLine_movingFreePlane_rankOne E li two line gen small σ diff
  have inf : M.base.Infinite := by
    intro finite
    obtain ⟨U,d,zero⟩ := normalForms_singleLine_zeroFiber M line
    have cap := affineDim_le_of_dimAtMost (normalForms_finiteBase_fibers M finite 0)
    rw [zero,subspace_affineDim,d] at cap
    norm_num at cap
  obtain ⟨T,A,N,single,out,values,_⟩ := sixQuaternary_infiniteBase_adapted M inf
  have rank (q : Vec K 4) : (jacobian N.outputs q).rank = (jacobian M.outputs (T q)).rank :=
    M.jacobianRank_changeCoordinates N T (LinearEquiv.refl K _) values q
  obtain ⟨r,ray⟩ := baseLineQuotient_lowJacobian_line N A single out
  let e := T (baseLineCoordinates K r)
  have cover (q : Vec K 4) (low : (jacobian E.H q).rank≤1) : q∈K ∙ e := by
    have small' : (jacobian N.outputs (T.symm q)).rank≤1 := by rw [rank,T.apply_symm_apply];exact low
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (ray _ small')
    exact Submodule.mem_span_singleton.mpr ⟨s,(T.map_smul s _).symm.trans ((congrArg T hs).trans (T.apply_symm_apply _))⟩
  have axis : K ∙ p=K ∙ e := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr (cover p one.le))
    (by rw [finrank_span_singleton np];exact (finrank_span_le_card _).trans (by simp))
  have all (q : Vec K 4) (low : (jacobian E.H q).rank≤1) : q∈K ∙ p := axis ▸ cover q low
  let t := T.symm p
  have low : (jacobian N.outputs t).rank≤1 := by rw [rank,T.apply_symm_apply];exact one.le
  have dead : ¬ (t 0≠0 ∨ t 1≠0) := fun h ↦ (by decide : ¬3≤1) ((baseLineQuotient_jacobian_offPlane N A single out t h).trans low)
  push Not at dead
  let z : Vec K 2 := ![t 2,t 3]
  have coord : baseLineCoordinates K z=t := by funext i; fin_cases i <;> simp [baseLineCoordinates,z,dead.1,dead.2]
  have nz : z≠0 := fun h ↦ np (T.symm.map_eq_zero_iff.mp (coord.symm.trans ((congrArg (baseLineCoordinates K) h).trans (map_zero _))))
  obtain ⟨x,nx,mem⟩ := baseLineQuotient_lowKernel N A out z (coord ▸ low)
  have kernel : A.ker=K ∙ baseLineTensor x z := (Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr mem) (by rw [single,finrank_span_singleton (baseLineTensor_ne nx nz)])).symm
  refine ⟨p,T,A,x,z,np,on,one,all,?_,nx,nz,((congrArg T coord).trans (T.apply_symm_apply p)).symm,
    fun w ↦ (values w).symm.trans (out w),?_⟩
  · obtain ⟨v,lines⟩ := sixQuaternary_conjugateNormalLine E li two
    intro τ q hq
    let Z := (geometricPlaneAction n τ (geometricEndpointFreePlane E)).map (endpointNormalProjection E)
    obtain ⟨J,budget,variation⟩ := endpointConjugate_variationRank E two τ
    obtain ⟨y,hy,proj⟩ := hq
    have base : M.mapValue q=0 := proj ▸ funext (endpointConjugate_normalZero E two τ y hy)
    have inside : (jacobian E.H q).mulVecLin.range≤J := by
      rintro _ ⟨s,rfl⟩
      have inc : M.mapValue (s+q)-M.mapValue s=(jacobian E.H q).mulVecLin s := by
        funext i
        change eval (s+q) (M.outputs i)-eval s (M.outputs i)=(jacobian M.outputs q).row i ⬝ᵥ s
        rw [quadric_normalIncrement (M.quadratic i),show eval q (M.outputs i)=0 from congrFun base i,
          M.jacobian_quadric_row]
        ring
      exact inc ▸ variation q ⟨y,hy,proj⟩ s
    apply all
    exact (finrank_range_mulVecLin _).symm.le.trans ((Submodule.finrank_mono inside).trans
      (budget.trans ((Submodule.finrank_mono (lines τ)).trans ((finrank_span_le_card _).trans (by simp)))))
  · rw [kernel]
    apply congrArg (fun u : Vec K 7 ↦ K ∙ u)
    funext j;fin_cases j <;> simp [baseLineTensor,baseLineMixedMap,baseLineTransverse]

end DimensionGrowth
