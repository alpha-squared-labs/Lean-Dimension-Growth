/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankTwoMixed
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Exact rank factorization through a two-dimensional space. For a
rank-two shift, both endpoints of a rank-one intersection factor
through the same pair of rectangular matrices as the shift. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

structure DeterminantRankTwoFactorization (T : Mat k 3) where
  left : Matrix (Fin 3) (Fin 2) k
  right : Matrix (Fin 2) (Fin 3) k
  retract : Matrix (Fin 2) (Fin 3) k
  sectionMap : Matrix (Fin 3) (Fin 2) k
  factor : left*right=T
  leftInverse : retract*left=1
  rightInverse : right*sectionMap=1

theorem determinantSplit_rankTwoFactor (T : Mat k 3) (rk : T.rank=2) :
    Nonempty (DeterminantRankTwoFactorization T) := by
  let f := T.mulVecLin
  let W := f.range
  have dim : finrank k W=2 := T.finrank_range_mulVecLin.trans rk
  let e := (Module.finBasisOfFinrankEq k W dim).equivFun
  let L := W.subtype.comp e.symm.toLinearMap
  let R := e.toLinearMap.comp f.rangeRestrict
  have inj : Function.Injective L := W.subtype_injective.comp e.symm.injective
  have sur : Function.Surjective R := e.surjective.comp (LinearMap.range_eq_top.mp f.range_rangeRestrict)
  obtain ⟨P,pl⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  obtain ⟨Q,rq⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  have lr : L.comp R=f := by ext v; simp [L,R,e]
  refine ⟨⟨LinearMap.toMatrix' L,LinearMap.toMatrix' R,LinearMap.toMatrix' P,LinearMap.toMatrix' Q,?_,?_,?_⟩⟩
  · rw [←LinearMap.toMatrix'_comp,lr]
    exact Matrix.toMatrix'_mulVecLin T
  · rw [←LinearMap.toMatrix'_comp,pl,LinearMap.toMatrix'_id]
  · rw [←LinearMap.toMatrix'_comp,rq,LinearMap.toMatrix'_id]

theorem determinantSplit_rankTwoEndpointRange (T X : Mat k 3) (rt : T.rank=2)
    (lo : X.rank≤1) (hi : (X+T).rank≤1) : X.mulVecLin.range≤T.mulVecLin.range := by
  let S := X.mulVecLin.range
  let D := (X+T).mulVecLin.range
  have contained : T.mulVecLin.range≤S⊔D := by
    rintro _ ⟨v,rfl⟩
    have x : X *ᵥ v∈S⊔D := (show S≤S⊔D from le_sup_left) ⟨v,rfl⟩
    have y : (X+T) *ᵥ v∈S⊔D := (show D≤S⊔D from le_sup_right) ⟨v,rfl⟩
    have diff := (S⊔D).sub_mem y x
    simpa only [Matrix.add_mulVec,add_sub_cancel_left,Matrix.mulVecLin_apply] using diff
  have dim := Submodule.finrank_add_le_finrank_add_finrank S D
  change finrank k (S⊔D : Submodule k (Vec k 3))≤finrank k S+finrank k D at dim
  have eq : T.mulVecLin.range=S⊔D := Submodule.eq_of_le_of_finrank_le contained (by
    change finrank k (S⊔D : Submodule k (Vec k 3))≤finrank k T.mulVecLin.range
    rw [finrank_range_mulVecLin,rt]
    apply dim.trans
    change finrank k X.mulVecLin.range+finrank k (X+T).mulVecLin.range≤2
    simp only [finrank_range_mulVecLin]
    omega)
  exact eq ▸ (le_sup_left : S≤S⊔D)

theorem determinantMatrix_fixRange (D T X : Mat k 3) (fix : D*T=T) (inside : X.mulVecLin.range≤T.mulVecLin.range) :
    D*X=X := by
  apply Matrix.mulVecLin_injective
  apply LinearMap.ext
  intro v
  obtain ⟨w,eq⟩ := inside (show X.mulVecLin v∈X.mulVecLin.range from ⟨v,rfl⟩)
  change T *ᵥ w=X *ᵥ v at eq
  change (D*X) *ᵥ v=X *ᵥ v
  rw [←mulVec_mulVec,←eq,mulVec_mulVec,fix]

namespace DeterminantRankTwoFactorization

def lift {T : Mat k 3} (f : DeterminantRankTwoFactorization T) (Y : Mat k 2) : Mat k 3 :=
  f.left*Y*f.right

def project {T : Mat k 3} (f : DeterminantRankTwoFactorization T) (X : Mat k 3) : Mat k 2 :=
  f.retract*X*f.sectionMap

variable {T : Mat k 3} (f : DeterminantRankTwoFactorization T)

theorem project_lift (Y : Mat k 2) : f.project (f.lift Y)=Y := by
  change f.retract*(f.left*Y*f.right)*f.sectionMap=Y
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,f.leftInverse,one_mul,Matrix.mul_assoc,f.rightInverse,mul_one]

theorem lift_rank (Y : Mat k 2) : (f.lift Y).rank=Y.rank := by
  apply le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  calc
    Y.rank = (f.project (f.lift Y)).rank := congrArg Matrix.rank (f.project_lift Y).symm
    _ ≤ (f.lift Y).rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem lift_shift (Y : Mat k 2) : f.lift (Y+1)=f.lift Y+T := by
  simp only [lift,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,f.factor]

theorem lift_project_on_pair (rt : T.rank=2) (X : Mat k 3) (lo : X.rank≤1) (hi : (X+T).rank≤1) :
    f.lift (f.project X)=X := by
  have left : (f.left*f.retract)*T=T := by
    calc
      _ = (f.left*f.retract)*(f.left*f.right) := congrArg ((f.left*f.retract)*·) f.factor.symm
      _ = f.left*f.right := by rw [←Matrix.mul_assoc,Matrix.mul_assoc f.left f.retract f.left,f.leftInverse,Matrix.mul_one]
      _ = T := f.factor
  have right : T*(f.sectionMap*f.right)=T := by
    calc
      _ = (f.left*f.right)*(f.sectionMap*f.right) := congrArg (·*(f.sectionMap*f.right)) f.factor.symm
      _ = f.left*f.right := by rw [Matrix.mul_assoc f.left,←Matrix.mul_assoc f.right,f.rightInverse,Matrix.one_mul]
      _ = T := f.factor
  have lx := determinantMatrix_fixRange _ T X left (determinantSplit_rankTwoEndpointRange T X rt lo hi)
  have trans : (Xᵀ+Tᵀ).rank≤1 := by rw [←transpose_add,rank_transpose]; exact hi
  have tr := determinantSplit_rankTwoEndpointRange Tᵀ Xᵀ (T.rank_transpose.trans rt)
    (X.rank_transpose.le.trans lo) trans
  have rx := determinantMatrix_fixRange _ Tᵀ Xᵀ (show (f.sectionMap*f.right)ᵀ*Tᵀ=Tᵀ by rw [←transpose_mul,right]) tr
  have rightX : X*(f.sectionMap*f.right)=X := Matrix.transpose_injective (by rw [transpose_mul,rx])
  change f.left*(f.retract*X*f.sectionMap)*f.right=X
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,lx,Matrix.mul_assoc,rightX]

theorem trace_lift (A : Mat k 3) (Y : Mat k 2) :
    (A*f.lift Y).trace=((f.right*A*f.left)*Y).trace := by
  change (A*(f.left*Y*f.right)).trace=_
  rw [←Matrix.mul_assoc A _ f.right,trace_mul_comm _ f.right]
  simp only [Matrix.mul_assoc]

theorem compression_scalar (A : Mat k 3) : (∃ c : k,f.right*A*f.left=c • 1) ↔ ∃ c : k,T*A*T=c • T := by
  have liftComp : f.lift (f.right*A*f.left)=T*A*T := by
    simp only [lift,←f.factor,Matrix.mul_assoc]
  have liftScal (c : k) : f.lift (c • 1)=c • T := by
    simp only [lift,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,f.factor]
  constructor
  · rintro ⟨c,eq⟩
    exact ⟨c,liftComp.symm.trans ((congrArg f.lift eq).trans (liftScal c))⟩
  · rintro ⟨c,eq⟩
    exact ⟨c,(Function.LeftInverse.injective f.project_lift) (liftComp.trans (eq.trans (liftScal c).symm))⟩

end DeterminantRankTwoFactorization
end DimensionGrowth
