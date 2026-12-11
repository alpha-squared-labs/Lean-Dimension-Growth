/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPlaneSectionCounts
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.LinePlaneHeights
import Mathlib.Data.Set.Card.Arithmetic

/-! Counting rational lines on an integral cubic surface by integral
plane cubic sections. Two successful planes detect every line except
possibly the entire vector vertex of rank two. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem line_le_of_two_points (U V : Submodule k (Vec k 4)) (ur : finrank k U = 2)
    (p q : Point k 4) (ne : p ≠ q) (pu : p ∈ linearPoints U) (qu : q ∈ linearPoints U)
    (pv : p ∈ linearPoints V) (qv : q ∈ linearPoints V) : U ≤ V := by
  let W := Submodule.span k (Set.range ![p.rep,q.rep])
  have below (E : Submodule k (Vec k 4)) (hp : p ∈ linearPoints E) (hq : q ∈ linearPoints E) : W ≤ E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hp
    · exact hq
  have rank : finrank k W = 2 := (finrank_span_eq_card
    (Projectivization.linearIndependent_pair_iff_ne.mpr ne)).trans (Fintype.card_fin _)
  exact (Submodule.eq_of_le_of_finrank_le (below U pu qu) (ur.trans rank.symm).le) ▸ below V pv qv

/-- In the original projective coordinates, a line through two vertex
points is contained in the vertex unless the points coincide. A common
vertex point on the pencil axis is excluded by construction. -/
theorem cubicSurface_twoPlane_detection (F : Poly k 4) (A B U : Submodule k (Vec k 4))
    (avoid : Disjoint (A ⊓ B) (cubicVertexSpace F)) (ur : finrank k U = 2)
    (p q : Point k 4) (pu : p ∈ linearPoints U) (pa : p ∈ linearPoints A)
    (qu : q ∈ linearPoints U) (qb : q ∈ linearPoints B) :
    p.rep ∉ cubicVertexSpace F ∨ q.rep ∉ cubicVertexSpace F ∨ U ≤ cubicVertexSpace F := by
  by_cases pv : p.rep ∈ cubicVertexSpace F
  · by_cases qv : q.rep ∈ cubicVertexSpace F
    · have ne : p ≠ q := by
        rintro rfl
        exact p.rep_ne_zero (Submodule.disjoint_def.mp avoid _ ⟨pa,qb⟩ pv)
      exact Or.inr (Or.inr (line_le_of_two_points U _ ur p q ne pu qu pv qv))
    · exact Or.inr (Or.inl qv)
  · exact Or.inl pv

/-- The only possible exceptional line equals the whole vector vertex. -/
theorem cubicSurface_vertexLines_count (F : Poly k 4) (L : Submodule k (Vec k 4)) (lr : finrank k L = 2)
    (avoid : Disjoint L (cubicVertexSpace F)) :
    CardBound {U ∈ surfaceLines F | U ≤ cubicVertexSpace F} 1 := by
  let V := cubicVertexSpace F
  have dim := Submodule.finrank_sup_add_finrank_inf_eq L V
  rw [show L ⊓ V = ⊥ from avoid.eq_bot, finrank_bot,lr,add_zero] at dim
  have total : finrank k (L ⊔ V : Submodule k (Vec k 4)) ≤ 4 :=
    (Submodule.finrank_le _).trans_eq (finrank_fin_fun k)
  have bound : 2 + finrank k V ≤ 4 := dim ▸ total
  have vr : finrank k V ≤ 2 := Nat.le_of_add_le_add_left bound
  have sub : {U ∈ surfaceLines F | U ≤ cubicVertexSpace F}.Subsingleton := by
    intro U hu W hw
    exact (Submodule.eq_of_le_of_finrank_le hu.2 (vr.trans_eq hu.1.1.symm)).trans
      (Submodule.eq_of_le_of_finrank_le hw.2 (vr.trans_eq hw.1.1.symm)).symm
  exact ⟨sub.finite,by exact_mod_cast (Set.ncard_le_one sub.finite).mpr sub⟩

/-- Uniformly in the coefficients, rational lines of relative Plücker
height at most R on a K-integral cubic surface number O_K(R^(3/4)).
The proof uses the projective curve part of BCK on ternary cubics. -/
theorem cubicSurface_lineParameterCount_of_curves (curveBounds : ProjectiveCurvePointBounds)
    (K : Type) [Field K] [NumberField K] : ∃ H : ℝ, 0 < H ∧
    ∀ F : Poly K 4, F.IsHomogeneous 3 → Irreducible F → ∀ R : ℝ, 2 ≤ R →
      CardBound {U ∈ surfaceLines F | planeHeight U ≤ R} (H*R^(3/4:ℝ)) := by
  classical
  obtain ⟨planes,rank,tests⟩ := cubicSurface_testPlanes K
  obtain ⟨a,ha,curves⟩ := cubicPlaneSection_pointCount_of_curves curveBounds K
  choose c one height using fun P : planes ↦ fixedPlane_lineIntersection_height P.val (rank _ P.property)
  let D := 1 + ∑ i : planes, c i
  have positive (i : planes) : 0 ≤ c i := zero_le_one.trans (one i)
  have hd : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ ↦ positive i))
  have pos : 0 < D := zero_lt_one.trans_le hd
  have le (i : planes) : c i ≤ D := (Finset.single_le_sum (f := c) (fun j _ ↦ positive j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  let M := a*D^(3/4:ℝ)*6
  have pm : 0 < M := by dsimp [M]; positivity
  refine ⟨2*M+1,by positivity,?_⟩
  intro F hom irr R hR
  have pr : 0 < R := by linarith
  have rle : R ≤ D*R := le_mul_of_one_le_left pr.le hd
  obtain ⟨A,hA,B,hB,gA,gB,axis,avoid⟩ := tests F hom irr
  let X (P : Submodule K (Vec K 4)) := {p ∈ atHeight (hypersurface F ∩ linearPoints P) (D*R) |
    p.rep ∉ cubicVertexSpace F}
  let Y (P : Submodule K (Vec K 4)) := {U ∈ surfaceLines F | ∃ p ∈ X P, p ∈ linearPoints U}
  have per (P : Submodule K (Vec K 4)) (hp : P ∈ planes) (good : ∀ U ∈ surfaceLines F, ¬ U ≤ P) :
      CardBound (Y P) (M*R^(3/4:ℝ)) := by
    have pts := (curves F hom P (rank P hp) good (D*R) (hR.trans rle)).subset
      (show X P ⊆ atHeight (hypersurface F ∩ linearPoints P) (D*R) from fun _ h ↦ h.1)
    refine (cardBound_of_set_cover pts (Y P) (fun p ↦ {U ∈ surfaceLines F | p.val ∈ linearPoints U})
      (fun U h ↦ by obtain ⟨p,hp,hu⟩ := h.2; exact ⟨⟨p,hp⟩,h.1,hu⟩)
      (by norm_num : (0:ℝ) ≤ 6) (fun p ↦ surfaceLines_through_point hom irr p.val p.property.2)).weaken ?_
    rw [Real.mul_rpow pos.le pr.le]
    dsimp only [M]
    exact le_of_eq (by ring)
  have cover := ((per A hA gA).union (per B hB gB)).union
    (cubicSurface_vertexLines_count F _ axis avoid)
  let S := {U ∈ surfaceLines F | planeHeight U ≤ R}
  have sub : S ⊆ (Y A ∪ Y B) ∪ {U ∈ surfaceLines F | U ≤ cubicVertexSpace F} := by
    rintro U ⟨line,short⟩
    have meet (P : planes) (good : ¬ U ≤ P.val) :
        ∃ p ∈ linearPoints U, p ∈ linearPoints P.val ∧ p.mulHeight ≤ D*R := by
      obtain ⟨p,hu,hp,ht⟩ := height P U line.1 good
      exact ⟨p,hu,hp,ht.trans (mul_le_mul (le P) short (Height.mulHeight_pos _).le pos.le)⟩
    obtain ⟨p,pu,pa,ph⟩ := meet ⟨A,hA⟩ (gA U line)
    obtain ⟨q,qu,qb,qh⟩ := meet ⟨B,hB⟩ (gB U line)
    rcases cubicSurface_twoPlane_detection F A B U avoid line.1 p q pu pa qu qb with nv | nv | v
    · exact Or.inl (Or.inl ⟨line,p,⟨⟨⟨line.2 _ pu,pa⟩,ph⟩,nv⟩,pu⟩)
    · exact Or.inl (Or.inr ⟨line,q,⟨⟨⟨line.2 _ qu,qb⟩,qh⟩,nv⟩,qu⟩)
    · exact Or.inr ⟨line,v⟩
  refine (cover.subset sub).weaken ?_
  have oneR : 1 ≤ R^(3/4:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  linarith

theorem cubicSurface_lineParameterCount (pub : Claim.publishedCounting)
    (K : Type) [Field K] [NumberField K] : ∃ H : ℝ, 0 < H ∧
    ∀ F : Poly K 4, F.IsHomogeneous 3 → Irreducible F → ∀ R : ℝ, 2 ≤ R →
      CardBound {U ∈ surfaceLines F | planeHeight U ≤ R} (H*R^(3/4:ℝ)) :=
  cubicSurface_lineParameterCount_of_curves (projectiveCurvePointBounds_of_published pub) K

end DimensionGrowth
