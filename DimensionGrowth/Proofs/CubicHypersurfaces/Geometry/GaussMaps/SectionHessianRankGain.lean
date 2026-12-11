/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHessianPencil
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftRanks
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator

/-! An anisotropic section-vertex direction increases the rank of a
Hessian that is already nonsingular on the whole hyperplane. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [Infinite k] {n : ℕ}

theorem sectionHessian_full_of_anisotropic {F : Poly k n} (hom : F.IsHomogeneous 3)
    {H : Submodule k (Vec k n)} (width : finrank k H+1=n)
    (g e : Vec k n) (off : g∉H) (he : e∈H)
    (nondeg : restrictedMatrixRadical (hessian F g) H=⊥)
    (van : ∀ u∈H,∀ v∈H,u ⬝ᵥ hessian F e *ᵥ v=0)
    (anis : e ⬝ᵥ hessian F g *ᵥ e≠0) : ∃ y : Vec k n,n≤(hessian F y).rank := by
  let M := hessian F e
  let N := hessian F g
  let l := dotProductEquiv k (Fin n) (N *ᵥ e)
  have value (x : Vec k n) : l x=x ⬝ᵥ N *ᵥ e := dotProduct_comm (N *ᵥ e) x
  have live : l e≠0 := (value e).trans_ne anis
  let W := H ⊓ l.ker
  have no : e∉W := fun h ↦ live h.2
  have size : finrank k W+1=finrank k H := by
    have nz : l.comp H.subtype≠0 := fun eq ↦ live (DFunLike.congr_fun eq ⟨e,he⟩)
    have sz := Module.Dual.finrank_ker_add_one_of_ne_zero nz
    rwa [LinearMap.ker_comp,←Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype] at sz
  have W_e : W ⊔ k ∙ e=H := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem ..).mpr he))
    rw [Submodule.finrank_sup_span_singleton no,size]
  have H_g : H ⊔ k ∙ g=⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [Submodule.finrank_sup_span_singleton off,width,finrank_fin_fun])
  have dead : W≤M.mulVecLin.ker := by
    intro x hx
    let a := dotProductEquiv k (Fin n) (M *ᵥ x)
    have atA (v : Vec k n) : a v=v ⬝ᵥ M *ᵥ x := dotProduct_comm (M *ᵥ x) v
    have cross : g ⬝ᵥ M *ᵥ x=0 := (cubicHessian_triple_swap hom e g x).trans
      ((hessian_isSymm F g).dotProduct_mulVec_comm.trans ((value x).symm.trans hx.2))
    have sub : H ⊔ k ∙ g≤a.ker := sup_le (fun v hv ↦ (atA v).trans (van v hv x hx.1))
      ((Submodule.span_singleton_le_iff_mem ..).mpr ((atA g).trans cross))
    change M *ᵥ x=0
    apply dotProduct_eq_zero
    intro v
    exact ((dotProduct_comm ..).trans ((atA v).symm.trans (sub (H_g.symm ▸ Submodule.mem_top))))
  have rad : restrictedMatrixRadical N W=⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨xw,hxw⟩ := (mem_restrictedMatrixRadical N W x).mp hx
    let a := dotProductEquiv k (Fin n) (N *ᵥ x)
    have atA (v : Vec k n) : a v=v ⬝ᵥ N *ᵥ x := dotProduct_comm (N *ᵥ x) v
    have perp : e ⬝ᵥ N *ᵥ x=0 := (hessian_isSymm F g).dotProduct_mulVec_comm.trans ((value x).symm.trans xw.2)
    have sub : W ⊔ k ∙ e≤a.ker := sup_le (fun v hv ↦ (atA v).trans (hxw v hv))
      ((Submodule.span_singleton_le_iff_mem ..).mpr ((atA e).trans perp))
    apply (nondeg ▸ (show x∈restrictedMatrixRadical N H from
      (mem_restrictedMatrixRadical N H x).mpr ⟨xw.1,fun v hv ↦ (atA v).symm.trans (sub (W_e.symm ▸ hv))⟩))
  have hr : restrictedMatrixRadical M H=H := le_antisymm inf_le_left (fun x hx ↦
    (mem_restrictedMatrixRadical M H x).mpr ⟨hx,fun v hv ↦ van v hv x hx⟩)
  have act : M *ᵥ e≠0 := by
    intro z
    apply anis
    rw [←cubicHessian_triple_swap hom e g e,z,dotProduct_zero]
  have line : k ∙ (M *ᵥ e)≤H.map M.mulVecLin :=
    (Submodule.span_singleton_le_iff_mem ..).mpr (Submodule.mem_map_of_mem he)
  have pos := Submodule.finrank_mono line
  rw [finrank_span_singleton act] at pos
  have base := restrictedMatrix_rank_lower M (hessian_isSymm F e) H
  dsimp only at base
  rw [hr,Nat.sub_self,zero_add] at base
  obtain ⟨t,_,gain⟩ := symmetricPencil_rankGain M N (hessian_isSymm F e) W dead
  rw [rad,finrank_bot,Nat.sub_zero] at gain
  refine ⟨e+t • g,?_⟩
  have lin : hessian F (e+t • g)=M+t • N := by simp only [M,N,←cubicHessianMap_apply hom,map_add,map_smul]
  rw [lin]
  omega

end DimensionGrowth
