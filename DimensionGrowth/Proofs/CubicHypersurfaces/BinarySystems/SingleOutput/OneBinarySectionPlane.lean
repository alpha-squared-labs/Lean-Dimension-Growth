/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.OneBinarySectionRadical
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineRestrictedPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.OneBinarySectionMinimumRank
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicDoubleLinePolarWitness

/-! The Hessian restricted to any two-dimensional quotient plane of
the ternary boundary attains full binary rank somewhere on the section. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] {n : ℕ}

theorem oneBinaryOutput_sectionPlane [Infinite k] [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {E S W H : Submodule k (Vec k n)} (binary : oneBinaryOutput F E S H) (ew : E≤W) (wh : W≤H)
    (width : finrank k E+2=finrank k W) (hyp : finrank k W+1=finrank k H) :
    ∃ h∈H,restrictedMatrixRadical (hessian F h) W=E := by
  let rankAt (z : H) := finrank k W-finrank k (restrictedMatrixRadical (hessian F z.val) W)
  obtain ⟨r,⟨h,rfl⟩,peak⟩ := BddAbove.exists_isGreatest_of_nonempty
    (show BddAbove (Set.range rankAt) from ⟨finrank k W,fun _ ⟨z,eq⟩ ↦ eq ▸ (show rankAt z≤finrank k W from Nat.sub_le ..)⟩) (Set.range_nonempty _)
  let B := restrictedMatrixRadical (hessian F h.val) W
  have inside : E≤B := by
    intro a ha
    refine (mem_restrictedMatrixRadical _ _ _).mpr ⟨ew ha,?_⟩
    intro v hv
    change v ⬝ᵥ hessian F h.val *ᵥ a=0
    rw [cubicHessian_mul_swap hom]
    exact oneBinaryOutput_vertexPair_zero hom binary ha (wh hv) h.property
  refine ⟨h.val,h.property,?_⟩
  change B=E
  by_contra diff
  have strict := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inside (Ne.symm diff))
  have low (z : H) : rankAt z≤1 := by
    have bound := peak (Set.mem_range_self z)
    change rankAt z≤finrank k W-finrank k B at bound
    omega
  obtain ⟨v,vb,out⟩ := Set.not_subset.mp (show ¬B≤E from fun sub ↦ diff (le_antisymm sub inside))
  have vw : v∈W := vb.1
  have rad (z : H) : restrictedMatrixRadical (hessian F z.val) B=B := by
    obtain ⟨t,_,gain⟩ := restrictedPencil_rankGain (hessian F h.val) (hessian F z.val) (hessian_isSymm F _) B W rfl
    have eq : hessian F (h.val+t • z.val)=hessian F h.val+t • hessian F z.val := by
      simp only [←cubicHessianMap_apply hom,map_add,map_smul]
    rw [←eq] at gain
    have upper := peak (Set.mem_range_self (h+t • z))
    change finrank k W-finrank k (restrictedMatrixRadical (hessian F (h.val+t • z.val)) W)≤finrank k W-finrank k B at upper
    apply Submodule.eq_of_le_of_finrank_le inf_le_left
    change finrank k B≤finrank k (restrictedMatrixRadical (hessian F z.val) B)
    omega
  have orth (z : H) : v∈restrictedMatrixRadical (hessian F z.val) W := by
    have perp := ((mem_restrictedMatrixRadical (hessian F z.val) B v).mp ((rad z).symm ▸ vb)).2 v vb
    have bound := low z
    dsimp only [rankAt] at bound
    exact isotropic_mem_radical_of_rank_one _ (hessian_isSymm F _) W (by omega) v vw perp
  have plane : W≤restrictedMatrixRadical (hessian F v) H := by
    intro w hw
    refine (mem_restrictedMatrixRadical _ _ _).mpr ⟨wh hw,?_⟩
    intro z hz
    change z ⬝ᵥ hessian F v *ᵥ w=0
    rw [cubicHessian_triple_swap hom v z w,(hessian_isSymm F z).dotProduct_mulVec_comm]
    exact ((mem_restrictedMatrixRadical _ _ _).mp (orth ⟨z,hz⟩)).2 w hw
  have contradiction := oneBinaryOutput_singularSectionDirection hom binary v (wh vw) out
  have lower := Submodule.finrank_mono plane
  omega

end DimensionGrowth
