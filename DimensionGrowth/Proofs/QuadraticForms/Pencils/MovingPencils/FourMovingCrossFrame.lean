/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.MovingPencilCrossFunctionals
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilCommonRadicalOutput
import Mathlib.LinearAlgebra.Projection

/-! Put the moving cross pair of a rank-four pencil in the given
normal parameters. Its two coefficient directions and the one
common radical span the whole three-dimensional moving kernel span. -/

public noncomputable section
open Module Matrix Submodule
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] [NeZero (2:k)] {m : ℕ}

theorem crossSection (P : Pencil k m) (W A : Submodule k (Vec k m))
    (image : ∀ t : Vec k 2,t≠0 → W.map (P.matrix t).mulVecLin=A) (z : Vec k m) (out : z∉coordinateAnnihilator A) :
    ∃ L : Vec k 2 →ₗ[k] W, ∀ a t,2*(z ⬝ᵥ (P.matrix t) *ᵥ (L a : Vec k m))=a ⬝ᵥ t := by
  let H := P.crossAtColumn W z
  have sur : Function.Surjective H.flip := LinearMap.flip_surjective_iff₂.mpr (P.crossAtColumn_injective W A image z out)
  obtain ⟨J,right⟩ := H.flip.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  let E := dotProductEquiv k (Fin 2)
  let L := (2:k)⁻¹ • (J.comp E.toLinearMap)
  refine ⟨L,fun a t ↦ ?_⟩
  have eq : H.flip (J (E a))=E a := DFunLike.congr_fun right (E a)
  have ev : z ⬝ᵥ (P.matrix t) *ᵥ (J (E a) : Vec k m)=a ⬝ᵥ t := DFunLike.congr_fun eq t
  change 2*(z ⬝ᵥ (P.matrix t) *ᵥ ((2:k)⁻¹ • (J (E a) : Vec k m)))=_
  rw [mulVec_smul,dotProduct_smul,smul_eq_mul,ev,mul_inv_cancel_left₀ (NeZero.ne (2:k))]

/-- Two moving coefficient directions and one common-radical vector
give independent coordinates. The section is normalized simultaneously
at every normal parameter. -/
theorem threeSpace_crossFrame_of_vector (P : Pencil k m) (W A : Submodule k (Vec k m))
    (image : ∀ t : Vec k 2,t≠0 → W.map (P.matrix t).mulVecLin=A) (z : Vec k m) (out : z∉coordinateAnnihilator A)
    (dim : finrank k W=3) (v : Vec k m) (hv : v∈P.commonRadical) (nv : v≠0) (inside : v∈W) :
    ∃ (L : Vec k 2 →ₗ[k] Vec k m),
      (∀ a t,2*(z ⬝ᵥ (P.matrix t) *ᵥ L a)=a ⬝ᵥ t) ∧
      (∀ a,L a∈W) ∧ ∀ w∈W,∃ (a : Vec k 2) (b : k),w=L a+b • v := by
  obtain ⟨J,values⟩ := P.crossSection W A image z out
  let V : W := ⟨v,inside⟩
  let L := W.subtype.comp J
  let f := J.coprod ((LinearMap.id : k →ₗ[k] k).smulRight V)
  have kernel : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    rintro ⟨a,b⟩ h
    have eq : L a+b • v=0 := congrArg Subtype.val (LinearMap.mem_ker.mp h)
    have ca : a=0 := by
      apply dotProduct_eq_zero
      intro t
      rw [←values]
      have all : ∀ t : Vec k 2,v∈(P.matrix t).mulVecLin.ker := by
        simpa only [commonRadical,Submodule.mem_iInf] using hv
      have tr := congrArg (fun u : Vec k m ↦ (P.matrix t) *ᵥ u) eq
      simp only [mulVec_add,mulVec_smul,show (P.matrix t) *ᵥ v=0 from all t,smul_zero,add_zero,mulVec_zero] at tr
      rw [show (P.matrix t) *ᵥ (J a : Vec k m)=0 from tr,dotProduct_zero,mul_zero]
    subst a
    rw [map_zero,zero_add,smul_eq_zero,or_iff_left nv] at eq
    exact Prod.ext rfl eq
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank k (Vec k 2 × k)=finrank k W from by rw [finrank_prod,finrank_fin_fun,CommSemiring.finrank_self,dim])
    (f:=f)).mp kernel
  refine ⟨L,values,fun a ↦ (J a).property,?_⟩
  intro w hw
  obtain ⟨⟨a,b⟩,h⟩ := onto (⟨w,hw⟩ : W)
  exact ⟨a,b,(congrArg Subtype.val h).symm⟩

theorem threeSpace_crossFrame (P : Pencil k m) (W A : Submodule k (Vec k m))
    (image : ∀ t : Vec k 2,t≠0 → W.map (P.matrix t).mulVecLin=A) (z : Vec k m) (out : z∉coordinateAnnihilator A)
    (dim : finrank k W=3) (common : finrank k P.commonRadical=1) (inside : P.commonRadical≤W) :
    ∃ (L : Vec k 2 →ₗ[k] Vec k m) (v : Vec k m), v∈P.commonRadical ∧ v≠0 ∧
      (∀ a t,2*(z ⬝ᵥ (P.matrix t) *ᵥ L a)=a ⬝ᵥ t) ∧
      (∀ a,L a∈W) ∧ ∀ w∈W,∃ (a : Vec k 2) (b : k),w=L a+b • v := by
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp common.ge)
  obtain ⟨L,h⟩ := P.threeSpace_crossFrame_of_vector W A image z out dim v hv nv (inside hv)
  exact ⟨L,v,hv,nv,h⟩

end DimensionGrowth.Pencil
