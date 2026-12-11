/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.SectionSilentDirection

/-! Off a hyperplane, full effectiveness bounds the kernel of the mixed
pairing on the section vertex by one dimension. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] {n : ℕ}

private theorem hyperplane_orthogonal_zero {H : Submodule k (Vec k n)} (width : finrank k H+1=n)
    {p : Vec k n} (off : p∉H) {v : Vec k n} (along : ∀ x∈H,x ⬝ᵥ v=0) (atP : p ⬝ᵥ v=0) : v=0 := by
  let l := dotProductEquiv k (Fin n) v
  have atX (x : Vec k n) : l x=x ⬝ᵥ v := dotProduct_comm v x
  have span : H ⊔ k ∙ p=⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [Submodule.finrank_sup_span_singleton off,width,finrank_fin_fun])
  have all : H ⊔ k ∙ p≤l.ker := sup_le (fun x hx ↦ (atX x).trans (along x hx))
    ((Submodule.span_singleton_le_iff_mem ..).mpr ((atX p).trans atP))
  apply dotProduct_eq_zero
  intro x
  exact (show l x=0 from all (span.symm ▸ Submodule.mem_top))

theorem oneBinaryOutput_silent_of_mixedZero [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {E S H : Submodule k (Vec k n)} (binary : oneBinaryOutput F E S H) (width : finrank k H+1=n)
    {p : Vec k n} (off : p∉H) {e : Vec k n} (he : e∈E) (mixed : ∀ h∈H,h ⬝ᵥ hessian F p *ᵥ e=0) :
    ∀ h∈H,hessian F h *ᵥ e=0 := by
  intro h hh
  apply hyperplane_orthogonal_zero width off
  · intro x hx
    rw [cubicHessian_mul_swap hom h e]
    exact oneBinaryOutput_vertexPair_zero hom binary he hx hh
  · exact (cubicHessian_triple_swap hom h p e).trans (mixed h hh)

theorem oneBinaryOutput_activeMixedDirection [Infinite k] [NeZero (2:k)] {F : Poly k n}
    (hom : F.IsHomogeneous 3) (full : effective F=n) {A E S H : Submodule k (Vec k n)}
    (binary : oneBinaryOutput F E S H) (width : finrank k H+1=n) (sub : A≤E) (dim : 2≤finrank k A)
    {p : Vec k n} (off : p∉H) : ∃ b∈A,∃ z∈H,z ⬝ᵥ hessian F p *ᵥ b≠0 := by
  by_contra! van
  let l := (dotProductEquiv k (Fin n) (hessian F p *ᵥ p)).comp A.subtype
  have ker : l.ker≠⊥ := by
    intro eq
    have total := l.finrank_range_add_finrank_ker
    rw [eq,finrank_bot,add_zero] at total
    have low := l.range.finrank_le
    rw [total,finrank_self] at low
    omega
  obtain ⟨b,hb,nb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ker
  have val : b.val≠0 := fun eq ↦ nb (Subtype.ext eq)
  have silent := oneBinaryOutput_silent_of_mixedZero hom binary width off (sub b.property) (van b.val b.property)
  apply sectionSilent_hessian_ne hom full width val silent p off
  apply hyperplane_orthogonal_zero width off (van b.val b.property)
  exact (hessian_isSymm F p).dotProduct_mulVec_comm.trans ((dotProduct_comm ..).trans (show l b=0 from hb))

end DimensionGrowth
