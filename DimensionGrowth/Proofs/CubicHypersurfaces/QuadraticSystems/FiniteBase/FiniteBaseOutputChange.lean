/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricFrameTests
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Coordinate changes of the quadratic output system under an invertible
normal block, an invertible tangent block and an arbitrary shear. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.NormalForms

variable {k : Type} [Field k] {f t : ℕ}

def changedOutput (S : Mat k f) (T : Mat k t) (Q : Fin f → Poly k t) (i : Fin f) : Poly k t :=
  linearPullback T.mulVecLin (∑ j,S j i • Q j)

def changedResidual (B : Matrix (Fin f) (Fin t) k) (T : Mat k t) (Q : Fin f → Poly k t) (R : Poly k t) : Poly k t :=
  (∑ j,normalFrameEntry B j*linearPullback T.mulVecLin (Q j))+linearPullback T.mulVecLin R

theorem changedOutput_map {l : Type} [Field l] (φ : k →+* l) (S : Mat k f) (T : Mat k t)
    (Q : Fin f → Poly k t) (i : Fin f) :
    map φ (changedOutput S T Q i)=changedOutput (S.map φ) (T.map φ) (fun i ↦ map φ (Q i)) i := by
  simp only [changedOutput,linearPullback_baseChange,Matrix.toMatrix'_mulVecLin,map_sum,smul_eq_C_mul,map_mul,map_C]
  rfl

private theorem changedOutput_vals (S : Mat k f) (T : Mat k t) (Q : Fin f → Poly k t)
    (x : Vec k t) (i : Fin f) :
    eval x (changedOutput S T Q i)=(Sᵀ*ᵥ(fun j ↦ eval (T*ᵥx) (Q j))) i := by
  simp [changedOutput,eval_linearPullback,mulVec,dotProduct,smul_eq_C_mul]

private theorem changedResidual_vals (B : Matrix (Fin f) (Fin t) k) (T : Mat k t)
    (Q : Fin f → Poly k t) (R : Poly k t) (x : Vec k t) :
    eval x (changedResidual B T Q R)=dot (B*ᵥx) (fun j ↦ eval (T*ᵥx) (Q j))+eval (T*ᵥx) R := by
  simp [changedResidual,normalFrameEntry,eval_linearPullback,dot,mulVec,dotProduct]

/-- The matrices S,B,T express old coordinates as (S a+B x,T x).
The transformed outputs are written as polynomials over the ground field. -/
theorem changeBlocks [Infinite k] (M : NormalForms k t f) (S : Mat k f) (B : Matrix (Fin f) (Fin t) k)
    (T : Mat k t) (su : IsUnit S.det) (tu : IsUnit T.det) :
    ∃ N : NormalForms k t f, (∀ i,N.outputs i=changedOutput S T M.outputs i) ∧
      (∀ x,N.mapValue x=Sᵀ*ᵥM.mapValue (T*ᵥx)) ∧ ∀ a x,
      dot (S*ᵥa+B*ᵥx) (M.mapValue (T*ᵥx))+eval (T*ᵥx) M.residual=
        dot a (N.mapValue x)+eval x N.residual := by
  have injS := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det S).mpr su)
  have ontoT := Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det T).mpr tu)
  let P := Fintype.linearCombination k M.outputs
  let J := (linearPullback T.mulVecLin).toLinearMap.comp P
  have injJ : Function.Injective J := by
    intro a b h
    apply M.independent.fintypeLinearCombination_injective
    apply MvPolynomial.funext
    intro y
    obtain ⟨x,rfl⟩ := ontoT y
    exact (eval_linearPullback T.mulVecLin x (P a)).symm.trans ((congrArg (eval x) h).trans (eval_linearPullback _ x (P b)))
  have li := (((Pi.basisFun k (Fin f)).linearIndependent.map' S.mulVecLin (LinearMap.ker_eq_bot.mpr injS)).map'
    J (LinearMap.ker_eq_bot.mpr injJ))
  have entry (i : Fin f) : J (S.mulVecLin (Pi.single i 1))=changedOutput S T M.outputs i := by
    simp [J,P,changedOutput,Fintype.linearCombination_apply]
  have ind : LinearIndependent k (changedOutput S T M.outputs) := by
    simpa only [Function.comp_def,Pi.basisFun_apply,entry] using li
  have hq (i : Fin f) : (changedOutput S T M.outputs i).IsHomogeneous 2 := by
    apply homogeneous_linearPullback
    exact (homogeneousSubmodule (Fin t) k 2).sum_mem fun j _ ↦ (homogeneousSubmodule (Fin t) k 2).smul_mem _ (M.quadratic j)
  have lin (j : Fin f) : (normalFrameEntry B j).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ ↦ (isHomogeneous_X k i).C_mul _
  have hr : (changedResidual B T M.outputs M.residual).IsHomogeneous 3 :=
    (IsHomogeneous.sum _ _ _ fun j _ ↦ (lin j).mul (homogeneous_linearPullback T.mulVecLin (M.quadratic j))).add
      (homogeneous_linearPullback T.mulVecLin M.cubic)
  let N : NormalForms k t f := ⟨_,hq,ind,_,hr⟩
  have vals (x) : N.mapValue x=Sᵀ*ᵥM.mapValue (T*ᵥx) := funext (changedOutput_vals S T M.outputs x)
  refine ⟨N,fun _ ↦ rfl,vals,fun a x ↦ ?_⟩
  rw [vals,show N.residual=changedResidual B T M.outputs M.residual from rfl,changedResidual_vals]
  change (S*ᵥa+B*ᵥx) ⬝ᵥ M.mapValue (T*ᵥx)+_=a ⬝ᵥ (Sᵀ*ᵥM.mapValue (T*ᵥx))+((B*ᵥx) ⬝ᵥ M.mapValue (T*ᵥx)+_)
  rw [add_dotProduct,dotProduct_transpose_mulVec,dotProduct_comm (S*ᵥa),add_assoc]

/-- A finite projective base and a nonempty open of finite fibres
are transported through the actual source and target linear isomorphisms. -/
theorem finiteBase_changeCoordinates (M N : NormalForms k t f)
    (T : Vec k t ≃ₗ[k] Vec k t) (D : Vec k f ≃ₗ[k] Vec k f)
    (values : ∀ x,N.mapValue x=D (M.mapValue (T x))) (base : M.base.Finite) (gen : M.genericallyFinite) :
    N.base.Finite ∧ N.genericallyFinite := by
  let P := Projectivization.map T.toLinearMap T.injective
  have inj : Function.Injective P := Projectivization.map_injective T.toLinearMap T.injective
  constructor
  · apply (base.preimage inj.injOn).subset
    intro p hp
    let y := T p.rep
    have ny : y≠0 := T.map_ne_zero_iff.mpr p.rep_ne_zero
    have van : M.mapValue y=0 := D.map_eq_zero_iff.mp ((values p.rep).symm.trans hp)
    obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep k y ny
    have project : P p=Projectivization.mk k y ny := by
      change Projectivization.map T.toLinearMap T.injective p=_
      conv_lhs => rw [←p.mk_rep]
      exact Projectivization.map_mk _ _ _ _
    change M.mapValue (P p).rep=0
    rw [project,←(show (a:k) • y=(Projectivization.mk k y ny).rep from ha)]
    funext i
    change eval ((a:k) • y) (M.outputs i)=0
    rw [(M.quadratic i).eval_smul,show eval y (M.outputs i)=0 from congrFun van i,mul_zero]
  · obtain ⟨g,⟨x,nz⟩,finite⟩ := gen
    refine ⟨linearPullback D.symm.toLinearMap g,⟨T.symm x,?_⟩,fun y hy ↦ ?_⟩
    · simpa only [eval_linearPullback,values,T.apply_symm_apply,LinearEquiv.coe_toLinearMap,D.symm_apply_apply] using nz
    · have fy := finite (D.symm y) (by simpa only [eval_linearPullback,LinearEquiv.coe_toLinearMap] using hy)
      apply (fy.preimage T.injective.injOn).subset
      intro x hx
      change M.mapValue (T x)=D.symm y
      apply D.injective
      rw [D.apply_symm_apply]
      exact (values x).symm.trans hx

end DimensionGrowth.NormalForms
