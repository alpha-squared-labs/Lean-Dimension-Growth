/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.OneBinarySectionRadical
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.SectionHessianRankGain
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineSquareRadicalHessian
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineTransverseKernel

/-! If the transverse quadric on the section vertex is nondegenerate,
the original cubic with a single nonsingular binary tangent output has
a full-rank Hessian. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [Infinite k] [NeZero (2:k)] {n : ℕ}

theorem oneBinaryOutput_nondegenerateVertex_fullHessian {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A E S H : Submodule k (Vec k n)} (binary : oneBinaryOutput F E S H)
    (dim : finrank k E+3=finrank k H) (pos : 0<finrank k E)
    (vertex : normalFlag F A E H (finrank k E)) : ∃ y : Vec k n,n≤(hessian F y).rank := by
  obtain ⟨h,hh,rad⟩ := oneBinaryOutput_sectionRadical hom binary dim
  have size : finrank k A+finrank k E=finrank k E := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rank⟩ := vertex
    exact rank
  have az : A=⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have width := vertex.2.2.1
  have proper : H≠⊤ := by rintro rfl;rw [finrank_top,finrank_fin_fun] at width;omega
  obtain ⟨p,_,off⟩ := Set.not_subset.mp (show ¬(⊤ : Submodule k (Vec k n))≤H from fun sub ↦ proper (top_unique sub))
  have zero (z : Vec k n) (hz : z∉H) : restrictedMatrixRadical (hessian F z) E=⊥ :=
    (offCentre_restrictedRadical hom vertex hz).trans az
  obtain ⟨t,nt,rank⟩ := restrictedPencil_rankGain (hessian F h) (hessian F p) (hessian_isSymm F h) E H rad
  let g := h+t • p
  have lin : hessian F g=hessian F h+t • hessian F p := by simp only [g,←cubicHessianMap_apply hom,map_add,map_smul]
  rw [zero p off,finrank_bot,Nat.sub_zero,←lin] at rank
  have full : restrictedMatrixRadical (hessian F g) H=⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have live : g∉H := by
    intro yes
    have sm : t • p∈H := by simpa only [g,add_sub_cancel_left] using H.sub_mem yes hh
    exact off ((H.smul_mem_iff nt).mp sm)
  obtain ⟨v,nv⟩ := (finrank_pos_iff_exists_ne_zero (R:=k) (M:=E)).mp pos
  obtain ⟨f,fv⟩ := Module.Projective.exists_dual_ne_zero k nv
  have nonzero : restrictedMatrixRadical (hessian F g) E≠E := by
    rw [zero g live];intro eq;rw [←eq,finrank_bot] at pos;omega
  obtain ⟨e,_,anis⟩ := anisotropic_off_covector E (hessian F g) (hessian_isSymm F g) nonzero f
    (fun z ↦ fv (DFunLike.congr_fun z v))
  exact sectionHessian_full_of_anisotropic hom width g e.val live (vertex.2.1 e.property) full
    (fun _ hu _ hv ↦ oneBinaryOutput_vertexPair_zero hom binary e.property hu hv) anis

end DimensionGrowth
