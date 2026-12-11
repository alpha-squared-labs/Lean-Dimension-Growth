/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.RelativeSplitQuadricHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineModelDescent
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineZeroRestriction
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputOriginalHeight

/-! A singular hyperplane S in a ground space D is a linear component
of a coordinate polar on D whenever D itself exceeds the dimension of
the geometric singular cone. Its height costs two copies of H(D). -/
public noncomputable section
open Matrix Module MvPolynomial Height
namespace DimensionGrowth

theorem singularHyperplane_relativeHeight (K : Type) [Field K] [NumberField K] (n r : ℕ) :
    ∃ C≥(1:ℝ),∀ (F : Poly K n) (S D : Submodule K (Vec K n)),
      F.IsHomogeneous 3 → singularCodim F r → finrank K D+r=n → S≤D →
      finrank K S+1=finrank K D → (S : Set _)⊆singularCone F →
      planeHeight S≤C*coeffHeight F*planeHeight D^2 := by
  obtain ⟨a,ha,factors⟩ := relativeSplitQuadric_height K n r
  obtain ⟨b,hb,samples⟩ := rationalHessianSamples_height (fun t : Fin n × Fin n × Fin n ↦ Pi.single t.1 (1:ℚ))
    (fun t ↦ t.2.1) (fun t ↦ t.2.2)
  refine ⟨a*b^finrank ℚ K,one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hb),?_⟩
  intro F S D hom cod dim sub one singular
  have witness : ∃ i : Fin n,∃ x∈D,eval x (polar F (Pi.single i 1))≠0 := by
    by_contra! van
    have every (v) (hv : v∈D) : v∈singularCone F := by
      apply (cubicHessian_self_zero_iff hom v).mp
      have grad : gradientAt F v=0 := funext fun j ↦ by
        simpa [eval_polar_eq_dot_gradient,dot,Pi.single_apply] using van j v hv
      rw [cubicHessian_mul_self hom,grad,smul_zero]
    have contained : (baseSpace D : Set _)⊆singularCone (geometric F) := by
      intro v hv
      refine ⟨baseSpace_vanishesOn D F (fun x hx ↦ (every x hx).1) v hv,fun j ↦ ?_⟩
      simpa only [geometric,pderiv_map] using baseSpace_vanishesOn D (pderiv j F) (fun x hx ↦ (every x hx).2 j) v hv
    obtain ⟨e,de,eq⟩ := cod
    have bound := affineDim_mono contained
    rw [subspace_affineDim,baseSpace_finrank,de] at bound
    have le : finrank K D≤e := by exact_mod_cast bound
    omega
  obtain ⟨i,x,hx,nx⟩ := witness
  obtain ⟨p,z,hp,zp,cut⟩ := relativeHyperplane_equation sub one
  let v : Vec K n := Pi.single i 1
  let Q := polar F v
  have quad := cubicPolar_homogeneous hom v
  obtain ⟨l,fac⟩ := FiveSingleLine.relativeQuadricFactor Q quad D S z cut p hp zp (fun t ht ↦ by
    change eval t (polar F v)=0
    rw [eval_polar_eq_dot_gradient,show gradientAt F t=0 from funext (singular ht).2]
    exact dotProduct_zero _)
  have active : l x≠0 := fun h ↦ nx ((fac x hx).trans (by rw [h,mul_zero]))
  have split := factors D (hessian F v) z l dim ⟨p,hp,zp.trans_ne one_ne_zero⟩ ⟨x,hx,active⟩ (by
    intro x y hx hy
    have e := quadric_normalIncrement quad x y
    change eval (x+y) Q=eval x Q+((quadricHessian K n Q)*ᵥy) ⬝ᵥ x+eval y Q at e
    rw [fac _ (D.add_mem hx hy),fac _ hx,fac _ hy,map_add,map_add,
      show quadricHessian K n Q=hessian F v from cubicHessianMap_apply hom v,dotProduct_comm (_*ᵥy) x] at e
    linear_combination -e)
  rw [cut] at split
  have tensor := samples K F hom.totalDegree_le
  simp only [map_coordinateAxis] at tensor
  have fixed := mulHeight_comp_le (fun p : Fin n × Fin n ↦ (i,p)) (fun p : Fin n × Fin n × Fin n ↦
    hessian F (Pi.single p.1 1) p.2.1 p.2.2)
  calc
    _ ≤ planeHeight S*planeHeight (D⊓l.ker) := le_mul_of_one_le_right (mulHeight_pos _).le (one_le_mulHeight _)
    _ ≤ _ := split
    _ ≤ a*planeHeight D^2*(b^finrank ℚ K*coeffHeight F) := mul_le_mul_of_nonneg_left (fixed.trans tensor)
      (mul_nonneg (zero_le_one.trans ha) (sq_nonneg _))
    _ = _ := by ring

end DimensionGrowth
