/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareCentralResidual
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareJointHeightBox
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.VariableDegreeSurfaceCut
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.Quadrics
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints

/-! Every nontangent slope has a uniform original-height point bound
with a saving of two thirds. The possible tangent hyperplane is a proper
section of the original geometrically integral cubic. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates.SquareFrame

private theorem residualHeight (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ C>(0:ℝ),∀ (d : ℕ) (G : Poly K (m+4)),(d=2 ∨ d=3) → geoForm d G → ∀ B≥(2:ℝ),
      CardBound (atHeight (hypersurface G) B) (C*B^((m:ℝ)+7/3)) := by
  obtain ⟨q,pq,countQ⟩ := DimensionGrowth.quadrics K (m+4) (1/3) (by norm_num)
  obtain ⟨a,κ,pa,_,pub⟩ := publishedCounting_proved K (m+3) (by omega)
  obtain ⟨l,pl,logs⟩ := logPower_height_bound κ (by norm_num : (0:ℝ)<1/12)
  refine ⟨max q (a*l),pq.trans_le (le_max_left ..),?_⟩
  rintro d G (rfl|rfl) g B two
  · have cap := countQ G g B two
    rw [show ((m+4:ℕ):ℝ)-2+1/3=(m:ℝ)+7/3 by push_cast;ring] at cap
    exact cap.weaken (mul_le_mul_of_nonneg_right (le_max_left q (a*l)) (by positivity))
  · have cap := (pub G 3 B g.1 g.irreducible two).2 rfl
    have one : 1≤B := by linarith
    have bp := zero_lt_one.trans_le one
    have root : (8/5:ℝ)≤Real.sqrt 3 := by
      have r := Real.sqrt_nonneg 3
      have rs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
      nlinarith
    have frac : 2/Real.sqrt 3≤5/4 := (div_le_iff₀ (Real.sqrt_pos_of_pos (by norm_num : (0:ℝ)<3))).mpr (by linarith)
    have exp : ((m+3:ℕ):ℝ)-2+2/Real.sqrt 3+1/12≤(m:ℝ)+7/3 := by push_cast;linarith
    apply cap.weaken
    calc _ ≤ a*B^(((m+3:ℕ):ℝ)-2+2/Real.sqrt 3)*(l*B^(1/12:ℝ)) := mul_le_mul_of_nonneg_left (logs B two) (by positivity)
         _ = a*l*B^(((m+3:ℕ):ℝ)-2+2/Real.sqrt 3+1/12) := by rw [Real.rpow_add bp _ (1/12:ℝ)];ring
         _ ≤ a*l*B^((m:ℝ)+7/3) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one exp) (mul_nonneg pa.le pl.le)
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

/-- Uniform in both the source hyperplane and the given presentation. -/
theorem nontangentSlope_count (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ C>(0:ℝ),∀ {F : Poly K (m+5)} {U : Submodule K (Vec K (m+5))} (M : SquareFrame F U),
      F.IsHomogeneous 3 → finrank K U=3 → ∀ s : Point K 2, M.sourceHyperplane s∉binaryDoubleSections F M.L.ker → ∀ B≥(2:ℝ),
      CardBound {p∈atHeight (hypersurface F) B | ∃ r : K,r≠0 ∧ M.L p.rep=r • s.rep} (C*B^((m:ℝ)+7/3)) := by
  classical
  obtain ⟨a,pa,estimate⟩ := residualHeight K m
  obtain ⟨c,pc,frames⟩ := minimumFrame_sectionTransfer K (m+5) (m+4) (by omega)
  let d := max 1 c
  have ou : 1≤d := le_max_left ..
  have dp := zero_lt_one.trans_le ou
  refine ⟨a*d^((m:ℝ)+7/3),by positivity,?_⟩
  intro F U M hom three s regular B two
  have bp : 0<B := by linarith
  have up := le_mul_of_one_le_left bp.le ou
  let W := M.sourceHyperplane s
  have dim := (M.sourceHyperplane_rank_height s).1
  have rank : finrank K W=m+4 := by dsimp only [W];omega
  obtain ⟨b,_,carry⟩ := frames W rank
  obtain ⟨q,R,degree,g,values⟩ := M.sourceHyperplane_residual three hom s regular b
  have cap := estimate q R degree g (d*B) (two.trans up)
  have width : c*B/relMinimum W 1≤d*B := (div_le_self (mul_nonneg pc.le bp.le)
    (relMinimum_one_le _ (by decide) (by omega))).trans (mul_le_mul_of_nonneg_right (le_max_right ..) bp.le)
  have counted := carry F 3 hom (hypersurface R) B _ (cap.subset (fun p hp ↦ ⟨hp.1.2,hp.2.trans width⟩))
  apply (counted.subset ?_).weaken (le_of_eq ?_)
  · rintro p ⟨hp,h,nh,eq⟩
    have mem : p∈linearPoints W := (M.sourceHyperplane_eq s p.rep).mpr (by rw [eq];simp only [Pi.smul_apply,smul_eq_mul];ring)
    refine ⟨⟨hp.1,mem,?_⟩,hp.2⟩
    let x := b.equivFun ⟨p.rep,mem⟩
    have read : frameEmbedding b x=p.rep := by simp [x,frameEmbedding]
    have zero : eval x R=0 := values x ⟨h,nh,read ▸ eq⟩ (read ▸ hp.1)
    have nx : x≠0 := b.equivFun.map_ne_zero_iff.mpr (fun h ↦ p.rep_ne_zero (congrArg Subtype.val h))
    obtain ⟨v,sv⟩ := Projectivization.exists_smul_eq_mk_rep K x nx
    change eval (Projectivization.mk K x nx).rep R=0
    rw [←sv,Units.smul_def,g.1.eval_smul,zero,mul_zero]
  · rw [Real.mul_rpow dp.le bp.le];ring

end DimensionGrowth.BinaryOutputCoordinates.SquareFrame
