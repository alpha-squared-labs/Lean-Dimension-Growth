/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineBilinearHeight
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Module.Submodule.Range

/-! A rank-two bilinear form on two original row kernels factors as
the dot product of two surjective pairs of coordinates. Appending the
pairs cuts out exactly the original left and right radicals. -/
public noncomputable section
open Matrix Module
namespace DimensionGrowth.FiveSingleLine

variable {k : Type} [Field k] {n : ℕ}

private theorem extendKernelRows {r : ℕ} (A : Matrix (Fin r) (Fin n) k) (sur : Function.Surjective A.mulVec)
    (f : A.mulVecLin.ker →ₗ[k] Vec k 2) (onto : Function.Surjective f) :
    ∃ G : Matrix (Fin 2) (Fin n) k,(∀ x : A.mulVecLin.ker,G*ᵥx.val=f x) ∧
      Function.Surjective (fromRows A G).mulVec ∧
      (fromRows A G).mulVecLin.ker=f.ker.map A.mulVecLin.ker.subtype := by
  obtain ⟨l,ext⟩ := f.exists_extend
  let G := l.toMatrix'
  have read (x : A.mulVecLin.ker) : G*ᵥx.val=f x := (l.toMatrix'_mulVec _).trans (DFunLike.congr_fun ext x)
  refine ⟨G,read,?_,?_⟩
  · intro t
    obtain ⟨v,hv⟩ := sur (t ∘ Sum.inl)
    obtain ⟨w,hw⟩ := onto ((t ∘ Sum.inr)-G*ᵥv)
    refine ⟨v+w.val,?_⟩
    rw [fromRows_mulVec,mulVec_add,mulVec_add,show A*ᵥw.val=0 from w.property,add_zero,hv,read,hw,add_sub_cancel]
    exact funext fun i ↦ by cases i <;> rfl
  · ext v
    change (fromRows A G)*ᵥv=0 ↔ ∃ w,w∈f.ker ∧ w.val=v
    rw [fromRows_mulVec]
    constructor
    · intro h
      let w : A.mulVecLin.ker := ⟨v,funext fun i ↦ congrFun h (.inl i)⟩
      exact ⟨w,(read w).symm.trans (funext fun i ↦ congrFun h (.inr i)),rfl⟩
    rintro ⟨w,hw,rfl⟩
    exact funext fun i ↦ by cases i with
      | inl i => exact congrFun (show A*ᵥw.val=0 from w.property) i
      | inr i => exact congrFun ((read w).trans hw) i

theorem bilinearRankTwo_frame {m r : ℕ} (A : Matrix (Fin m) (Fin n) k) (W : Matrix (Fin r) (Fin n) k)
    (sa : Function.Surjective A.mulVec) (sw : Function.Surjective W.mulVec)
    (J : A.mulVecLin.ker →ₗ[k] (W.mulVecLin.ker →ₗ[k] k)) (rank : finrank k J.range=2) :
    ∃ G B : Matrix (Fin 2) (Fin n) k,
      Function.Surjective (fromRows A G).mulVec ∧ Function.Surjective (fromRows W B).mulVec ∧
      (fromRows A G).mulVecLin.ker=J.ker.map A.mulVecLin.ker.subtype ∧
      (fromRows W B).mulVecLin.ker=J.flip.ker.map W.mulVecLin.ker.subtype ∧
      ∀ x : A.mulVecLin.ker,∀ y : W.mulVecLin.ker,J x y=(G*ᵥx.val) ⬝ᵥ (B*ᵥy.val) := by
  classical
  letI : Module.Free k J.range := Module.Free.of_divisionRing k J.range
  let b := finBasisOfFinrankEq k J.range rank
  let f := b.equivFun.toLinearMap.comp J.rangeRestrict
  let I := J.range.subtype.comp b.equivFun.symm.toLinearMap
  let g := (dotProductEquiv k (Fin 2)).symm.toLinearMap.comp I.flip
  have sf : Function.Surjective f := b.equivFun.surjective.comp (J.surjective_rangeRestrict)
  have si : Function.Injective I := Subtype.val_injective.comp b.equivFun.symm.injective
  have sg : Function.Surjective g := (dotProductEquiv k (Fin 2)).symm.surjective.comp
    (LinearMap.flip_surjective_iff₂.mpr si)
  have eval (x : A.mulVecLin.ker) (y : W.mulVecLin.ker) : J x y=f x ⬝ᵥ g y := by
    have left : I (f x)=J x := congrArg Subtype.val (b.equivFun.symm_apply_apply (J.rangeRestrict x))
    exact (DFunLike.congr_fun left y).symm.trans
      ((DFunLike.congr_fun ((dotProductEquiv k (Fin 2)).apply_symm_apply (I.flip y)) (f x)).symm.trans
        (dotProduct_comm (g y) (f x)))
  have kf : f.ker=J.ker := by
    ext x
    change b.equivFun (J.rangeRestrict x)=0 ↔ J x=0
    rw [b.equivFun.map_eq_zero_iff]
    exact ⟨fun h ↦ congrArg Subtype.val h,fun h ↦ Subtype.ext h⟩
  have kg : g.ker=J.flip.ker := by
    ext y
    change g y=0 ↔ J.flip y=0
    refine ⟨fun h ↦ LinearMap.ext fun x ↦ ?_,fun h ↦ dotProduct_eq_zero _ fun t ↦ ?_⟩
    · change J x y=0
      rw [eval,h,dotProduct_zero]
    · obtain ⟨x,rfl⟩ := sf t
      rw [dotProduct_comm,←eval];exact DFunLike.congr_fun h x
  obtain ⟨G,rg,sG,kG⟩ := extendKernelRows A sa f sf
  obtain ⟨B,rb,sB,kB⟩ := extendKernelRows W sw g sg
  exact ⟨G,B,sG,sB,kG.trans (congrArg _ kf),kB.trans (congrArg _ kg),fun x y ↦ by rw [rg,rb,eval]⟩

end DimensionGrowth.FiveSingleLine
