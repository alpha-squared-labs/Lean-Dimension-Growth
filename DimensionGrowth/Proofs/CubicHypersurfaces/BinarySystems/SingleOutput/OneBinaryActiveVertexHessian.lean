/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.OneBinaryActiveSection
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineSquareRadicalHessian
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftRanks
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator

/-! An active direction spanning the radical of the vertex quadric
provides two transverse Hessian entries. The remaining four directions
of the vertex contribute their entire rank in the pencil. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [Infinite k] [NeZero (2:k)] {n r : ℕ}

theorem oneBinaryOutput_activeVertexLine_fullHessian {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A E S H : Submodule k (Vec k n)} (binary : oneBinaryOutput F E S H)
    (dim : finrank k E+3=finrank k H) (vertex : normalFlag F A E H r) (line : finrank k A=1)
    (a : Vec k n) (inA : a∈A) (active : ∃ x∈H,hessian F x *ᵥ a≠0) :
    ∃ y : Vec k n,n≤(hessian F y).rank := by
  obtain ⟨h,_,rad,hit⟩ := oneBinaryOutput_activeSectionRadical hom binary dim a active
  let M := hessian F h
  have ae := vertex.1 inA
  have na : a≠0 := by rintro rfl;exact hit (mulVec_zero _)
  have axis : k ∙ a=A := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr inA)
    (by rw [line,finrank_span_singleton na])
  have width : finrank k H+1=n := vertex.2.2.1
  have proper : H≠⊤ := by rintro rfl;rw [finrank_top,finrank_fin_fun] at width;omega
  obtain ⟨p,_,off⟩ := Set.not_subset.mp (show ¬(⊤ : Submodule k (Vec k n))≤H from fun sub ↦ proper (top_unique sub))
  let N := hessian F p
  have ar : restrictedMatrixRadical N E=A := offCentre_restrictedRadical hom vertex off
  let W := E ⊓ M.mulVecLin.ker
  have outside : a∉W := fun aw ↦ hit aw.2
  have image : E.map M.mulVecLin≤coordinateAnnihilator H := by
    rintro _ ⟨x,xe,rfl⟩
    have inR : x∈restrictedMatrixRadical M H := rad.symm ▸ xe
    exact inR.2
  have span : k ∙ (M *ᵥ a)≤E.map M.mulVecLin := (Submodule.span_singleton_le_iff_mem ..).mpr (Submodule.mem_map_of_mem ae)
  have low := Submodule.finrank_mono span
  rw [finrank_span_singleton hit] at low
  have high := Submodule.finrank_mono image
  have ambient : finrank k H+finrank k (coordinateAnnihilator H)=n := coordinateAnnihilator_rank H
  have ann : finrank k (coordinateAnnihilator H)=1 := Nat.add_left_cancel (ambient.trans width.symm)
  have imageDim : finrank k (E.map M.mulVecLin)=1 := le_antisymm (high.trans_eq ann) low
  have size := subspace_map_nullity M.mulVecLin E
  change finrank k (E.map M.mulVecLin)+finrank k W=finrank k E at size
  have all : W ⊔ k ∙ a=E := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem ..).mpr ae))
    rw [Submodule.finrank_sup_span_singleton outside]
    omega
  have onW : restrictedMatrixRadical N W=⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨xw,hxw⟩ := (mem_restrictedMatrixRadical N W x).mp hx
    let l := dotProductEquiv k (Fin n) (N *ᵥ x)
    have atL (v : Vec k n) : l v=v ⬝ᵥ N *ᵥ x := dotProduct_comm (N *ᵥ x) v
    have perp : a ⬝ᵥ N *ᵥ x=0 := (hessian_isSymm F p).dotProduct_mulVec_comm.trans
      (((mem_restrictedMatrixRadical N E a).mp (ar.symm ▸ inA)).2 x xw.1)
    have van : W ⊔ k ∙ a≤l.ker := sup_le (fun v hv ↦ (atL v).trans (hxw v hv))
      ((Submodule.span_singleton_le_iff_mem ..).mpr ((atL a).trans perp))
    have xa : x∈A := ar ▸ (mem_restrictedMatrixRadical N E x).mpr ⟨xw.1,fun v hv ↦ (atL v).symm.trans (van (all.symm ▸ hv))⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (axis.symm ▸ xa)
    have kill : M *ᵥ (c • a)=0 := xw.2
    rw [mulVec_smul,smul_eq_zero,or_iff_left hit] at kill
    simp [kill]
  have base := restrictedMatrix_rank_lower M (hessian_isSymm F h) H
  dsimp only at base
  rw [show restrictedMatrixRadical M H=E from rad] at base
  obtain ⟨t,_,gain⟩ := symmetricPencil_rankGain M N (hessian_isSymm F h) W inf_le_right
  rw [onW,finrank_bot,Nat.sub_zero] at gain
  refine ⟨h+t • p,?_⟩
  have lin : hessian F (h+t • p)=M+t • N := by simp only [M,N,←cubicHessianMap_apply hom,map_add,map_smul]
  rw [lin]
  omega

end DimensionGrowth
