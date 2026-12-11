/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.TernaryCubicOrdinaryNodes
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricGroundVertexBoundary
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryHessian
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibilityProjection
import Mathlib.Combinatorics.Nullstellensatz

/-! The marked ordinary node on the actual three-coordinate boundary
of the residue-field section-vertex frame. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem ternaryQuotient_node {K : Type} [Field K] [NeZero (2:K)] {n m : ℕ}
    {F : Poly K n} (hom : F.IsHomogeneous 3) {E S H : Submodule K (Vec K n)}
    (binary : oneBinaryOutput F E S H) (I : Vec K m →ₗ[K] Vec K n) (inj : Function.Injective I) (range : I.range=H)
    (T : Vec K m →ₗ[K] Vec K 3) (onto : Function.Surjective T) {D : Poly K 3} (dh : D.IsHomogeneous 3)
    (eq : linearPullback I F=linearPullback T D) :
    ∃ v : Vec K 3,hessian D v *ᵥ v=0 ∧ (hessian D v).rank=2 := by
  obtain ⟨_,sh,_,L,f,Q,sur,active,sym,det,ker,_,output⟩ := binary
  obtain ⟨s,fs⟩ : ∃ s : S,f s≠0 := by by_contra! zero;exact active (LinearMap.ext zero)
  have node := binaryTangent_restriction hom sh s L f Q sur sym det ker fs output
  obtain ⟨u,hu⟩ : s.val∈I.range := range ▸ sh s.property
  have size : finrank K H=m := range ▸ (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun K)
  have mill : I.toMatrix'.mulVecLin=I := LinearMap.ext I.toMatrix'_mulVec
  have gram := flagFrame_gramRank I.toMatrix' (hessian F s.val) (by rw [mill];exact inj)
  rw [mill,range,node.1] at gram
  have read := cubicHessian_rank_surjectivePullback T onto dh u
  rw [←eq,cubicHessian_linearPullback I hom u,hu,←Matrix.mul_assoc] at read
  refine ⟨T u,?_,?_⟩
  · have bilinear {d : ℕ} (A : Vec K m →ₗ[K] Vec K d) (G : Poly K d) (gh : G.IsHomogeneous 3) (x y : Vec K m) :
        x ⬝ᵥ hessian (linearPullback A G) u *ᵥ y=A x ⬝ᵥ hessian G (A u) *ᵥ A y := by
      rw [cubicHessian_linearPullback A gh,←mulVec_mulVec,←mulVec_mulVec,Matrix.dotProduct_mulVec,
        vecMul_transpose,A.toMatrix'_mulVec,A.toMatrix'_mulVec]
    have test (x : Vec K m) : T x ⬝ᵥ hessian D (T u) *ᵥ T u=0 := by
      rw [←bilinear T D dh x u,←eq,bilinear I F hom,hu]
      exact ((mem_restrictedMatrixRadical ..).mp (show s.val∈restrictedMatrixRadical (hessian F s.val) H by
        rw [node.1];exact s.property)).2 (I x) (range.le (I.mem_range_self x))
    funext i
    obtain ⟨x,hx⟩ := onto (Pi.single i (1:K))
    simpa [hx] using test x
  · rw [←read]
    exact Nat.add_left_cancel (gram.trans (node.2.trans size).symm)

theorem groundVertexFrame_ternaryNode {k : Type} [Field k] [Fintype k] [NeZero (2:Alg k)] {N n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) (large : 3<Fintype.card k)
    {H : Submodule k (Vec k n)} {E S : Submodule (Alg k) (Vec (Alg k) n)}
    (binary : oneBinaryOutput (geometric F) E S (baseSpace H))
    (J : Vec k n ≃ₗ[k] (Vec k N × Vec k 4)) (M : Mat k N) (B : Vec k 4 →ₗ[k] Vec k N)
    (C : Poly k 4) (ch : C.IsHomogeneous 3) (hyper : ∀ x,x∈H ↔ (J x).2 0=0)
    (model : ∀ x t,eval (J.symm (x,t)) F=t 0*quad M x+t 0*dot x (B t)+eval t C) :
    let D := linearPullback (flagTailLift (k:=k) (b:=3)) C
    ∃ v : Vec (Alg k) 3,hessian (geometric D) v *ᵥ v=0 ∧ (hessian (geometric D) v).rank=2 := by
  intro D
  let b := finBasis k H
  let I := frameEmbedding b
  let T := (LinearMap.funLeft k k Fin.succ).comp ((LinearMap.snd k (Vec k N) (Vec k 4)).comp (J.toLinearMap.comp I))
  have range : I.range=H := by simp [I,frameEmbedding,LinearMap.range_comp_of_range_eq_top _ b.equivFun.symm.range]
  have onto : Function.Surjective T := by
    intro z
    let v := J.symm (0,flagTailLift z)
    have atV : J v=(0,flagTailLift z) := J.apply_symm_apply _
    have vh : v∈H := (hyper v).mpr (by rw [atV];rfl)
    obtain ⟨w,hw⟩ : v∈I.range := by rwa [range]
    exact ⟨w,funext fun i ↦ by change (J (I w)).2 i.succ=z i;rw [hw,atV];rfl⟩
  have dh : D.IsHomogeneous 3 := homogeneous_linearPullback _ ch
  have eq : linearPullback I F=linearPullback T D := by
    apply sub_eq_zero.mp
    apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ ↦ Finset.univ)
    · intro i
      exact ((degreeOf_le_totalDegree _ _).trans ((homogeneous_linearPullback I hom).sub
        (homogeneous_linearPullback T dh)).totalDegree_le).trans_lt (by simpa using large)
    intro x _
    rw [map_sub,eval_linearPullback,eval_linearPullback,sub_eq_zero]
    have mark := (hyper (I x)).mp (range.le (I.mem_range_self x))
    have value := model (J (I x)).1 (J (I x)).2
    rw [J.symm_apply_apply,mark,zero_mul,zero_mul,zero_add,zero_add] at value
    change eval (I x) F=eval (T x) (linearPullback flagTailLift C)
    rw [value,eval_linearPullback]
    apply congrArg (fun t ↦ eval t C)
    ext i
    cases i using Fin.cases with
    | zero => exact mark
    | succ i => rfl
  let ι := algebraMap k (Alg k)
  let I' := (I.toMatrix'.map ι).mulVecLin
  let T' := (T.toMatrix'.map ι).mulVecLin
  have transfer : linearPullback I' (geometric F)=linearPullback T' (geometric D) := by
    exact (linearPullback_baseChange ι I F).symm.trans ((congrArg (MvPolynomial.map ι) eq).trans (linearPullback_baseChange ι T D))
  exact ternaryQuotient_node (hom.map ι) binary I' (frameEmbedding_baseChange b).1 (frameEmbedding_baseChange b).2
    T' (geometricQuotient_surjective T onto) (dh.map ι) transfer

end DimensionGrowth
