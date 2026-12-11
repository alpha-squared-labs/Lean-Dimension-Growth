/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionMixedDirections
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.OneBinarySectionPlane
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.RestrictedHyperplaneRankGain
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineSquareRadicalHessian

/-! A dependent mixed pairing at a rank-three five-dimensional section
vertex gives a full Hessian in nine variables. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [Infinite k] [NeZero (2:k)]

theorem oneBinaryOutput_dependentMixing_fullHessian {F : Poly k 9} (hom : F.IsHomogeneous 3) (full : effective F=9)
    {A E S H : Submodule k (Vec k 9)} (binary : oneBinaryOutput F E S H) (size : finrank k E=5)
    (vertex : normalFlag F A E H 3) {p : Vec k 9} (off : p∉H) {e : Vec k 9} (he : e∈E) (ne : e≠0)
    (mixed : ∀ v∈H,v ⬝ᵥ hessian F p *ᵥ e=0) : ∃ g : Vec k 9,9≤(hessian F g).rank := by
  have width := vertex.2.2.1
  have dimA : finrank k A+3=finrank k E := by obtain ⟨_,_,_,_,_,_,_,_,_,_,d⟩ := vertex;exact d
  have silent := oneBinaryOutput_silent_of_mixedZero hom binary width off he mixed
  obtain ⟨b,hb,z,hz,hit⟩ := oneBinaryOutput_activeMixedDirection hom full binary width vertex.1 (by omega) off
  let N := hessian F p
  let l := dotProductEquiv k (Fin 9) (N *ᵥ b)
  have value (x : Vec k 9) : l x=x ⬝ᵥ N *ᵥ b := dotProduct_comm (N *ᵥ b) x
  let W := H ⊓ l.ker
  have cut : finrank k W+1=finrank k H := by
    have nz : l.comp H.subtype≠0 := fun eq ↦ hit ((value z).symm.trans (DFunLike.congr_fun eq ⟨z,hz⟩))
    have sz := Module.Dual.finrank_ker_add_one_of_ne_zero nz
    rwa [LinearMap.ker_comp,←Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype] at sz
  have radE : restrictedMatrixRadical N E=A := offCentre_restrictedRadical hom vertex off
  have ew : E≤W := fun v hv ↦ ⟨vertex.2.1 hv,(value v).trans (((mem_restrictedMatrixRadical N E b).mp (radE.symm ▸ hb)).2 v hv)⟩
  obtain ⟨h,hh,rad⟩ := oneBinaryOutput_sectionPlane hom binary ew (show W≤H from inf_le_left) (by omega) cut
  obtain ⟨t,nt,gain⟩ := restrictedPencil_rankGain (hessian F h) N (hessian_isSymm F h) E W rad
  let g := h+t • p
  have lin : hessian F g=hessian F h+t • N := by simp only [g,N,←cubicHessianMap_apply hom,map_add,map_smul]
  rw [radE,←lin] at gain
  have out : g∉H := by
    intro yes
    have sm : t • p∈H := by simpa only [g,add_sub_cancel_left] using H.sub_mem yes hh
    exact off ((H.smul_mem_iff nt).mp sm)
  have pair (x : Vec k 9) (hx : x∈H) : x ⬝ᵥ hessian F g *ᵥ b=t*(l x) := by
    have zero : x ⬝ᵥ hessian F h *ᵥ b=0 := by
      rw [cubicHessian_mul_swap hom h b]
      exact oneBinaryOutput_vertexPair_zero hom binary (vertex.1 hb) hx hh
    rw [lin,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,zero,zero_add,smul_eq_mul,value]
  have orth (x : Vec k 9) : x∈W ↔ x∈H ∧ x ⬝ᵥ hessian F g *ᵥ b=0 := by
    change (x∈H ∧ l x=0) ↔ _
    exact and_congr_right fun hx ↦ by rw [pair x hx,mul_eq_zero,or_iff_right nt]
  have act : z ⬝ᵥ hessian F g *ᵥ b≠0 := (pair z hz).trans_ne (mul_ne_zero nt ((value z).trans_ne hit))
  have plane := restrictedHyperplane_rankGain (hessian F g) (hessian_isSymm F g) W H cut b (ew (vertex.1 hb)) orth z hz act
  have lift := sectionSilent_rankGain hom full width (vertex.2.1 he) ne silent g out
  exact ⟨g,by omega⟩

end DimensionGrowth
