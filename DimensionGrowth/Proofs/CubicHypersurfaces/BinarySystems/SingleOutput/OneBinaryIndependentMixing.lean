/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexReflectedKernels
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineSquareRadicalHessian
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineTransverseKernel

/-! In transverse rank three on the five-dimensional section vertex,
two independent mixed directions force a full nine-variable Hessian.
All spaces and both translated kernels are taken over the same field. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [Infinite k] [NeZero (2:k)]

theorem oneBinaryOutput_rankThree_dependentMixing {F : Poly k 9} (hom : F.IsHomogeneous 3)
    {A E S H : Submodule k (Vec k 9)} (binary : oneBinaryOutput F E S H)
    (size : finrank k E=5) (flag : normalFlag F A E H 3)
    (low : ∀ y,(hessian F y).rank<9) (p : Vec k 9) (off : p∉H) :
    ∃ a∈A,a≠0 ∧ ∀ v∈H,v ⬝ᵥ hessian F p *ᵥ a=0 := by
  by_contra! none
  have eH := flag.2.1
  have width := flag.2.2.1
  have dimA : finrank k A=2 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,sz⟩ := flag
    omega
  let M := hessian F p
  have radE : restrictedMatrixRadical M E=A := offCentre_restrictedRadical hom flag off
  have separates (e) (he : e∈E) (van : ∀ v∈H,v ⬝ᵥ M *ᵥ e=0) : e=0 := by
    have ae : e∈A := radE ▸ (mem_restrictedMatrixRadical M E e).mpr ⟨he,fun v hv ↦ van v (eH hv)⟩
    by_contra ne
    obtain ⟨v,hv,hit⟩ := none e ae ne
    exact hit (van v hv)
  obtain ⟨W,dimW,mem⟩ := sectionMixedOrthogonal_exists M (hessian_isSymm F p) E H separates
  have inside : A≤W := by
    intro a ha
    exact (mem a).mpr ⟨eH (flag.1 ha),((mem_restrictedMatrixRadical M E a).mp (radE.symm ▸ ha)).2⟩
  have van (h) (hh : h∈H) (e) (he : e∈E) (v) (hv : v∈H) : v ⬝ᵥ hessian F h *ᵥ e=0 := by
    rw [cubicHessian_mul_swap hom]
    exact oneBinaryOutput_vertexPair_zero hom binary he hv hh
  have translate (h) (hh : h∈H) :
      ∃ d∈W,d∉A ∧ hessian F (p+h) *ᵥ d=0 ∧ ∀ w∈W,∃ a∈A,hessian F (p+h) *ᵥ (w+a)=0 := by
    let P := hessian F (p+h)
    have out : p+h∉H := fun z ↦ off (by simpa only [add_sub_cancel_right] using H.sub_mem z hh)
    have keep (e) (he : e∈E) (v) (hv : v∈H) : v ⬝ᵥ P *ᵥ e=v ⬝ᵥ M *ᵥ e := by
      have add : P=M+hessian F h := by simp only [P,M,←cubicHessianMap_apply hom,map_add]
      rw [add,add_mulVec,dotProduct_add,van h hh e he v hv,add_zero]
    have rad : restrictedMatrixRadical P E=A := offCentre_restrictedRadical hom flag out
    have degen : restrictedMatrixRadical P H≠⊥ := by
      intro full
      have proper : restrictedMatrixRadical P E≠E := by
        rw [rad];intro eq;rw [eq,size] at dimA;omega
      obtain ⟨z,nz⟩ := (finrank_pos_iff_exists_ne_zero (R:=k) (M:=E)).mp (by omega)
      obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero k nz
      obtain ⟨e,_,anis⟩ := anisotropic_off_covector E P (hessian_isSymm F (p+h)) proper f
        (fun zf ↦ hf (DFunLike.congr_fun zf z))
      obtain ⟨y,hy⟩ := sectionHessian_full_of_anisotropic hom width (p+h) e.val out (eH e.property) full
        (fun _ hu _ hv ↦ oneBinaryOutput_vertexPair_zero hom binary e.property hu hv) anis
      exact (low y).not_ge hy
    apply sectionMixedRadical_lifts P (hessian_isSymm F (p+h)) H A W width (by omega) inside _ _ degen (low _)
    · intro x hx
      obtain ⟨xh,dead⟩ := (mem_restrictedMatrixRadical P H x).mp hx
      apply (mem x).mpr ⟨xh,?_⟩
      intro e he
      calc e ⬝ᵥ M *ᵥ x = x ⬝ᵥ M *ᵥ e := (hessian_isSymm F p).dotProduct_mulVec_comm
           _ = x ⬝ᵥ P *ᵥ e := (keep e he x xh).symm
           _ = e ⬝ᵥ P *ᵥ x := (hessian_isSymm F (p+h)).dotProduct_mulVec_comm
           _ = 0 := dead e (eH he)
    · intro a ha ar
      exact separates a (flag.1 ha) fun v hv ↦ (keep a (flag.1 ha) v hv).symm.trans (((mem_restrictedMatrixRadical P H a).mp ar).2 v hv)
  obtain ⟨w,hw,out,killed,_⟩ := translate 0 H.zero_mem
  rw [add_zero] at killed
  have vertex := sectionVertex_of_reflectedKernels hom H A p w ((mem w).mp hw).1 killed
    (fun a ha ↦ separates a (flag.1 ha)) (fun h hh a ha ↦ van h hh a (flag.1 ha))
    (fun h hh ↦ by obtain ⟨_,_,_,_,lift⟩ := translate h hh;exact lift w hw)
  rw [(oneBinaryOutput_sectionVertex_of_odd hom binary).1] at vertex
  exact out (radE ▸ (mem_restrictedMatrixRadical M E w).mpr ⟨vertex,((mem w).mp hw).2⟩)

end DimensionGrowth
