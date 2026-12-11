/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldLinearSections
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.SectionSurfacePoints

/-! All bad sections at the short-section cutoff in the cubic fourfold count. The
degree budget and height estimates for nonlinear components are applied
directly in the ambient space. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Count the union of the original rational points on all bad
three-space sections of height at most D, where D⁵ ≤ A B². This
includes the identically zero restrictions. -/
theorem cubicFourfold_badSectionPoints_of_surfaces (surfaces : EmbeddedSurfacePointBounds)
    (K : Type) [Field K] [NumberField K] (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly (Alg K) 6), F.IsHomogeneous 3 → Irreducible F →
      5 ≤ effective F → dimAtMost (singularCone F) 3 → ∀ B D : ℝ, 2 ≤ B → 1 ≤ D → D^5 ≤ A*B^2 →
      CardBound (atHeight {q : Point K 6 | eval (extendVec (algebraMap K (Alg K)) q.rep) F = 0 ∧
        ∃ U : Submodule K (Vec K 6), finrank K U = 4 ∧ planeHeight U ≤ D ∧
          badSurfaceSection F (baseSpace U) ∧ q ∈ linearPoints U} B) (C*B^(4+ε)) := by
  classical
  let η := ε/2
  have hp : 0 < η := half_pos hε
  obtain ⟨L, hL, linear⟩ := cubicFourfold_badLinearSectionPoints_of_surfaces surfaces K A ε hA hε
  obtain ⟨S, hS, each⟩ := sectionOffPlanes_height_count K η hp
    (fun δ hd _ ↦ surfaces K 5 δ hd η hp)
  obtain ⟨G, hG, family⟩ := grassmannBadSurface_height_count K (η/2) (half_pos hp)
  let M := G*S*(A*A^(η/2))
  have pm : 0 < M := mul_pos (mul_pos (zero_lt_one.trans_le hG) hS)
    (mul_pos (zero_lt_one.trans_le hA) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hA) _))
  refine ⟨L+M, add_pos hL pm, ?_⟩
  intro F hom irr rank sing B D hb hD cap
  have hB : 1 ≤ B := by linarith
  have pb := zero_lt_one.trans_le hB
  let T := {U : Submodule K (Vec K 6) | finrank K U = 4 ∧ planeHeight U ≤ D ∧
    badSurfaceSection F (baseSpace U) ∧ ∃ z ∈ baseSpace U, eval z F ≠ 0}
  have num := (family F D hom irr rank sing hD).subset
    (show T ⊆ _ from fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)
  let _ := num.1.fintype
  let pts (U : T) := atHeight (sectionOffPlanes K F (baseSpace U.val)) B
  let nonlinear := ⋃ U, pts U
  have pointBound (U : T) : CardBound (pts U) (S*B^(2+η)) := each F _ hom
    ((baseSpace_finrank _).trans U.property.1) U.property.2.2.2 B hb
  have nonBound : CardBound nonlinear (M*B^(4+ε)) := by
    refine (cardBound_of_finite_cover nonlinear pts (fun _ h ↦ Set.mem_iUnion.mp h) pointBound).weaken ?_
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    calc
      _ ≤ (G*D^(5+η/2))*(S*B^(2+η)) := mul_le_mul_of_nonneg_right num.2 (by positivity)
      _ = (G*S*(D^(5+η/2)*B^2))*B^η := by rw [Real.rpow_add pb, Real.rpow_two]; ring
      _ ≤ (G*S*((A*A^(η/2))*B^(4+η)))*B^η := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (badSection_heightBudget hA hB hD hp cap) (by positivity)) (by positivity)
      _ = M*B^(4+ε) := by
        rw [show 4+ε = (4+η)+η by dsimp [η]; ring, Real.rpow_add pb (4+η) η]
        ring
  have both := (linear F hom irr rank sing B D hB hD cap).union nonBound
  refine (both.subset ?_).weaken (add_mul ..).symm.le
  rintro q ⟨⟨van, U, dim, small, bad, inU⟩, height⟩
  let x := extendVec (algebraMap K (Alg K)) q.rep
  have mem : x ∈ baseSpace U := Submodule.subset_span ⟨q.rep, inU, rfl⟩
  by_cases full : ∀ z ∈ baseSpace U, eval z F = 0
  · exact Or.inl ⟨⟨U, dim, small, bad, Or.inl ⟨⟨(baseSpace_finrank _).trans dim, full⟩, mem⟩⟩, height⟩
  by_cases onPlane : ∃ W ∈ sectionPlanes F (baseSpace U), x ∈ W
  · exact Or.inl ⟨⟨U, dim, small, bad, Or.inr onPlane⟩, height⟩
  push Not at full onPlane
  let u : T := ⟨U, dim, small, bad, full⟩
  exact Or.inr (Set.mem_iUnion.mpr ⟨u, ⟨mem, van, onPlane⟩, height⟩)

theorem cubicFourfold_badSectionPoints (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection)
    (cubic : Claim.cubicSurfaces) (quad : Claim.quadrics) (pub : Claim.publishedCounting)
    (K : Type) [Field K] [NumberField K] (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly (Alg K) 6), F.IsHomogeneous 3 → Irreducible F →
      5 ≤ effective F → dimAtMost (singularCone F) 3 → ∀ B D : ℝ, 2 ≤ B → 1 ≤ D → D^5 ≤ A*B^2 →
      CardBound (atHeight {q : Point K 6 | eval (extendVec (algebraMap K (Alg K)) q.rep) F = 0 ∧
        ∃ U : Submodule K (Vec K 6), finrank K U = 4 ∧ planeHeight U ≤ D ∧
          badSurfaceSection F (baseSpace U) ∧ q ∈ linearPoints U} B) (C*B^(4+ε)) :=
  cubicFourfold_badSectionPoints_of_surfaces (embeddedSurfacePointBounds_of_published desc proj cubic quad pub) K A ε hA hε

end DimensionGrowth
