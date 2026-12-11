/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionPlanePoints
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldShortPlanes

/-! The full contribution of the linear components in the exceptional
three-space sections of a cubic fourfold. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem badSection_heightBudget {A B D ε : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hD : 1 ≤ D) (hε : 0 < ε) (cap : D^5 ≤ A*B^2) :
    D^(5+ε/2)*B^2 ≤ (A*A^(ε/2))*B^(4+ε) := by
  have pd := zero_lt_one.trans_le hD
  have pb := zero_lt_one.trans_le hB
  have d_le := (le_self_pow₀ hD (by decide : 5 ≠ 0)).trans cap
  have exp := Real.rpow_le_rpow pd.le d_le (half_pos hε).le
  calc
    _ = (D^5*D^(ε/2))*B^2 := by rw [Real.rpow_add pd]; norm_num
    _ ≤ ((A*B^2)*(A*B^2)^(ε/2))*B^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul cap exp (Real.rpow_nonneg pd.le _)
        (mul_nonneg (zero_le_one.trans hA) (sq_nonneg B))) (sq_nonneg B)
    _ = (A*A^(ε/2))*B^(4+ε) := by
      rw [Real.mul_rpow (zero_le_one.trans hA) (sq_nonneg B),
        show (B^2)^(ε/2) = B^ε by
          rw [← Real.rpow_two B, ← Real.rpow_mul pb.le, show 2*(ε/2) = ε by ring],
        Real.rpow_add pb]
      norm_num
      ring

/-- All points on the linear components of bad sections of height at
most D. The constant is chosen before the geometric cubic and the two
cutoffs. A contained three-space and planes over extension fields are
included. The surface estimates enter only for short descended planes. -/
theorem cubicFourfold_badLinearSectionPoints_of_surfaces (surfaces : EmbeddedSurfacePointBounds)
    (K : Type) [Field K] [NumberField K] (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly (Alg K) 6), F.IsHomogeneous 3 → Irreducible F →
      5 ≤ effective F → dimAtMost (singularCone F) 3 → ∀ B D : ℝ, 1 ≤ B → 1 ≤ D → D^5 ≤ A*B^2 →
      CardBound (atHeight {q : Point K 6 | ∃ U : Submodule K (Vec K 6), finrank K U = 4 ∧
        planeHeight U ≤ D ∧ badSurfaceSection F (baseSpace U) ∧
        let x := extendVec (algebraMap K (Alg K)) q.rep
        (baseSpace U ∈ fourfoldThreeSpaces F ∧ x ∈ baseSpace U) ∨
          ∃ W ∈ sectionPlanes F (baseSpace U), x ∈ W} B) (C*B^(4+ε)) := by
  classical
  obtain ⟨H, hH, whole⟩ := cubicFourfold_containedSpacePoints K
  obtain ⟨S, hS, short⟩ := cubicFourfold_shortPlanePoints_of_surfaces surfaces K ε hε
  obtain ⟨L, hL, each⟩ := remainingSectionPlanePoints K
  obtain ⟨G, hG, bad⟩ := grassmannBadSurface_height_count K (ε/2) (half_pos hε)
  let c := G*L*(A*A^(ε/2))
  have pc : 0 < c := by
    dsimp [c]
    exact mul_pos (mul_pos (zero_lt_one.trans_le hG) (zero_lt_one.trans_le hL))
      (mul_pos (zero_lt_one.trans_le hA) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hA) _))
  refine ⟨H+S+c, by linarith, ?_⟩
  intro F hom irr rank sing B D hB hD cap
  let ι := algebraMap K (Alg K)
  let T := {U : Submodule K (Vec K 6) | finrank K U = 4 ∧ planeHeight U ≤ D ∧
    badSurfaceSection F (baseSpace U) ∧ ∃ z ∈ baseSpace U, eval z F ≠ 0}
  have family := (bad F D hom irr rank sing hD).subset
    (show T ⊆ _ from fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)
  let _ := family.1.fintype
  let pts (U : T) := atHeight {q : Point K 6 | ∃ W ∈ sectionPlanes F (baseSpace U.val),
    (finrank K (rationalPart W) ≤ 2 ∨ B < planeHeight (rationalPart W)) ∧ extendVec ι q.rep ∈ W} B
  have per (U : T) : CardBound (pts U) (L*B^2) := each F (baseSpace U.val) hom
    ((baseSpace_finrank _).trans U.property.1) U.property.2.2.2 B hB
  let remaining := ⋃ U, pts U
  have remBound : CardBound remaining (c*B^(4+ε)) := by
    refine (cardBound_of_finite_cover remaining pts (fun _ h ↦ Set.mem_iUnion.mp h) per).weaken ?_
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    calc
      _ ≤ (G*D^(5+ε/2))*(L*B^2) := mul_le_mul_of_nonneg_right family.2 (by positivity)
      _ = G*L*(D^(5+ε/2)*B^2) := by ring
      _ ≤ G*L*((A*A^(ε/2))*B^(4+ε)) := mul_le_mul_of_nonneg_left
        (badSection_heightBudget hA hB hD hε cap) (by positivity)
      _ = _ := by ring
  have wholeBound := (whole F hom irr rank sing B hB).weaken
    (show H*B^4 ≤ H*B^(4+ε) by
      rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB (by push_cast; linarith))
        (zero_le_one.trans hH))
  have combined := (wholeBound.union (short F hom irr rank sing B hB)).union remBound
  refine (combined.subset ?_).weaken (le_of_eq (by ring))
  rintro q ⟨⟨U, dim, small, hbad, linear⟩, height⟩
  have geom : finrank (Alg K) (baseSpace U) = 4 := (baseSpace_finrank _).trans dim
  rcases linear with ⟨contained, inside⟩ | ⟨W, hW, inside⟩
  · exact Or.inl (Or.inl ⟨⟨baseSpace U, contained, inside⟩, height⟩)
  by_cases full : ∀ z ∈ baseSpace U, eval z F = 0
  · exact Or.inl (Or.inl ⟨⟨baseSpace U, ⟨geom, full⟩, hW.2.1 inside⟩, height⟩)
  push Not at full
  let u : T := ⟨U, dim, small, hbad, full⟩
  by_cases keep : finrank K (rationalPart W) ≤ 2 ∨ B < planeHeight (rationalPart W)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨u, ⟨⟨W, hW, keep, inside⟩, height⟩⟩)
  obtain ⟨rankW, eq⟩ := (geometricPlane_rationalPart W hW.1).resolve_left (fun h ↦ keep (Or.inl h))
  exact Or.inl (Or.inr ⟨⟨rationalPart W, rankW, le_of_not_gt (fun h ↦ keep (Or.inr h)),
    fun z hz ↦ hW.2.2 z (eq.le hz), inside⟩, height⟩)

theorem cubicFourfold_badLinearSectionPoints (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection)
    (cubic : Claim.cubicSurfaces) (quad : Claim.quadrics) (pub : Claim.publishedCounting)
    (K : Type) [Field K] [NumberField K] (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly (Alg K) 6), F.IsHomogeneous 3 → Irreducible F →
      5 ≤ effective F → dimAtMost (singularCone F) 3 → ∀ B D : ℝ, 1 ≤ B → 1 ≤ D → D^5 ≤ A*B^2 →
      CardBound (atHeight {q : Point K 6 | ∃ U : Submodule K (Vec K 6), finrank K U = 4 ∧
        planeHeight U ≤ D ∧ badSurfaceSection F (baseSpace U) ∧
        let x := extendVec (algebraMap K (Alg K)) q.rep
        (baseSpace U ∈ fourfoldThreeSpaces F ∧ x ∈ baseSpace U) ∨
          ∃ W ∈ sectionPlanes F (baseSpace U), x ∈ W} B) (C*B^(4+ε)) :=
  cubicFourfold_badLinearSectionPoints_of_surfaces (embeddedSurfacePointBounds_of_published desc proj cubic quad pub) K A ε hA hε

end DimensionGrowth
