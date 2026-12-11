/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.OneBinarySectionRadical
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockOppositeNonvertex
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftRanks

/-! Full effectiveness detects a section-vertex direction whose polar
vanishes all along a hyperplane. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [NeZero (2:k)] {n : ℕ}

theorem sectionSilent_hessian_ne {F : Poly k n} (hom : F.IsHomogeneous 3) (full : effective F=n)
    {H : Submodule k (Vec k n)} (width : finrank k H+1=n) {a : Vec k n} (na : a≠0)
    (silent : ∀ z∈H,hessian F z *ᵥ a=0) (x : Vec k n) (out : x∉H) : hessian F x *ᵥ a≠0 := by
  have zeroH (x : Vec k n) (hx : x∈H) : hessian F a *ᵥ x=0 := (cubicHessian_mul_swap hom a x).trans (silent x hx)
  intro dead
  let M := hessian F a
  have all : H ⊔ k ∙ x=⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [Submodule.finrank_sup_span_singleton out,width,finrank_fin_fun])
  have vanish : H ⊔ k ∙ x≤M.mulVecLin.ker := sup_le zeroH
    ((Submodule.span_singleton_le_iff_mem ..).mpr ((cubicHessian_mul_swap hom a x).trans dead))
  have bot := LinearMap.ker_eq_top.mp (top_unique (all ▸ vanish))
  have zm : M=0 := Matrix.mulVecLin_injective (by simpa using bot)
  have vert := (cubicHessianRank_zero_iff_vertex F hom a).mp (by change M.rank=0;rw [zm,rank_zero])
  obtain ⟨same,sz⟩ := vertex_kernel_rank F
  rw [full] at sz
  have zero := Submodule.finrank_eq_zero.mp (show finrank k (Fintype.linearCombination k fun i ↦ pderiv i F).ker=0 by omega)
  have killed : a∈(Fintype.linearCombination k fun i ↦ pderiv i F).ker := (Set.ext_iff.mp same a).mp vert
  rw [zero] at killed
  exact na killed

theorem sectionSilent_rankGain {F : Poly k n} (hom : F.IsHomogeneous 3) (full : effective F=n)
    {H : Submodule k (Vec k n)} (width : finrank k H+1=n) {a : Vec k n} (ha : a∈H) (na : a≠0)
    (silent : ∀ z∈H,hessian F z *ᵥ a=0) (g : Vec k n) (outside : g∉H) :
    finrank k H-finrank k (restrictedMatrixRadical (hessian F g) H)+2≤(hessian F g).rank := by
  have zeroH (x : Vec k n) (hx : x∈H) : hessian F a *ᵥ x=0 := (cubicHessian_mul_swap hom a x).trans (silent x hx)
  let D := restrictedMatrixRadical (hessian F g) H
  have inside : a∈D := by
    apply (mem_restrictedMatrixRadical _ H a).mpr ⟨ha,?_⟩
    intro z hz
    change z ⬝ᵥ hessian F g *ᵥ a=0
    rw [cubicHessian_mul_swap hom g a,(hessian_isSymm F a).dotProduct_mulVec_comm,zeroH z hz,dotProduct_zero]
  have axis : k ∙ (hessian F g *ᵥ a)≤D.map (hessian F g).mulVecLin :=
    (Submodule.span_singleton_le_iff_mem ..).mpr (Submodule.mem_map_of_mem inside)
  have low := Submodule.finrank_mono axis
  rw [finrank_span_singleton (sectionSilent_hessian_ne hom full width na silent g outside)] at low
  have base := restrictedMatrix_rank_lower (hessian F g) (hessian_isSymm F g) H
  change finrank k H-finrank k D+2*finrank k (D.map (hessian F g).mulVecLin)≤_ at base
  change finrank k H-finrank k D+2≤_
  omega

end DimensionGrowth
