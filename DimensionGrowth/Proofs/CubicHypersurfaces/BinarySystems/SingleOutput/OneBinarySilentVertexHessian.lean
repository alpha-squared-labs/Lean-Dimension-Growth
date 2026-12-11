/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.OneBinarySectionRadical
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineSquareRadicalHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.SectionSilentDirection

/-! A vertex radical killed all along the hyperplane still contributes
its two normal Hessian entries away from it, by full effectiveness. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [Infinite k] [NeZero (2:k)] {n r : ℕ}

theorem oneBinaryOutput_silentVertexLine_fullHessian {F : Poly k n} (hom : F.IsHomogeneous 3) (full : effective F=n)
    {A E S H : Submodule k (Vec k n)} (binary : oneBinaryOutput F E S H)
    (dim : finrank k E+3=finrank k H) (vertex : normalFlag F A E H r) (line : finrank k A=1)
    (a : Vec k n) (inA : a∈A) (na : a≠0) (silent : ∀ x∈H,hessian F x *ᵥ a=0) :
    ∃ y : Vec k n,n≤(hessian F y).rank := by
  obtain ⟨h,hh,rad⟩ := oneBinaryOutput_sectionRadical hom binary dim
  have width := vertex.2.2.1
  have proper : H≠⊤ := by rintro rfl;rw [finrank_top,finrank_fin_fun] at width;omega
  obtain ⟨p,_,off⟩ := Set.not_subset.mp (show ¬(⊤ : Submodule k (Vec k n))≤H from fun sub ↦ proper (top_unique sub))
  have ar := offCentre_restrictedRadical hom vertex off
  obtain ⟨t,nt,rank⟩ := restrictedPencil_rankGain (hessian F h) (hessian F p) (hessian_isSymm F h) E H rad
  let g := h+t • p
  have lin : hessian F g=hessian F h+t • hessian F p := by simp only [g,←cubicHessianMap_apply hom,map_add,map_smul]
  rw [ar,line,←lin] at rank
  have outside : g∉H := by
    intro yes
    have sm : t • p∈H := by simpa only [g,add_sub_cancel_left] using H.sub_mem yes hh
    exact off ((H.smul_mem_iff nt).mp sm)
  have base := sectionSilent_rankGain hom full width (vertex.2.1 (vertex.1 inA)) na silent g outside
  have positive : 0<finrank k E := by
    have sub := Submodule.finrank_mono vertex.1
    omega
  exact ⟨g,by omega⟩

end DimensionGrowth
