/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionLines
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionWidths
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLines

/-! The point count on good short three-space sections in the original
coordinates. Points on rational lines are tested after transferring the
lines back to the ambient space, before their heights are compared to D. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem surface_bound_at_small_heights {K : Type} [Field K] [NumberField K]
    (S : Set (Point K 4)) {c β : ℝ} (hc : 0 < c)
    (bound : ∀ T : ℝ, 2 ≤ T → CardBound (atHeight S T) (c*T^β)) {T : ℝ} (pos : 0 < T) :
    CardBound (atHeight S T) (c*(2*T)^β) := by
  by_cases unit : 1 ≤ T
  · exact (bound (2*T) (by linarith)).subset (fun q h ↦ ⟨h.1, h.2.trans (by linarith)⟩)
  · have empty : atHeight S T = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun q h ↦ unit (q.one_le_mulHeight.trans h.2))
    rw [empty]
    exact ⟨Set.finite_empty, by simp; positivity⟩

/-- For an exponent β on the complement of the surface lines, the two
terms come from the frame count and the lines in the original embedding. -/
theorem goodSections_height_count (lineEstimate : Claim.lineCount) {β : ℝ}
    (surface : cubicSurfaceSectionEstimate β) (hβ : 0 ≤ β) (upper : β ≤ 4)
    (K : Type) [Field K] [NumberField K] (m : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K (m+1)), geoForm 3 F → ∀ B D : ℝ, 2 ≤ B → 1 ≤ D →
      CardBound (atHeight {q ∈ hypersurface F | ∃ U : Submodule K (Vec K (m+1)), finrank K U = 4 ∧
        planeHeight U ≤ D ∧ ¬badSurfaceSection (geometric F) (baseSpace U) ∧ q ∈ linearPoints U} B)
        (C * (D^(((m:ℝ)+(1-β/4))+η)*B^β + D^((m:ℝ)+η)*(D+B^2))) := by
  classical
  obtain ⟨H, hH, localBound⟩ := surface K
  obtain ⟨c, hc, getBasis⟩ := minimumFrame_sectionTransfer K (m+1) 4 (by decide)
  let V := H*(2*c)^β
  have hv : 0 < V := by dsimp [V]; positivity
  obtain ⟨P, hP, off⟩ := shortSection_minimum_sum K m β V η hβ upper hv hη
  obtain ⟨Q, hQ, short⟩ := shortAmbientLinePoints lineEstimate K m η hη
  obtain ⟨R, hR, long⟩ := longSectionLinePoints lineEstimate K m H η hH hη
  refine ⟨max P (Q+R), hP.trans_le (le_max_left ..), ?_⟩
  intro F hf B D hb hD
  let S := {U : Submodule K (Vec K (m+1)) | finrank K U = 4 ∧ planeHeight U ≤ D ∧
    ¬badSurfaceSection (geometric F) (baseSpace U)}
  have small : ∀ U ∈ S, finrank K U = 4 ∧ planeHeight U ≤ D := fun _ h ↦ ⟨h.1,h.2.1⟩
  choose b _ transfer using fun U : S ↦ getBasis U.val U.property.1
  let G (U : S) := linearPullback (frameEmbedding (b U)) F
  have good (U : S) := goodSurface_in_frame (b U) hf.1 U.property.2.2
  have localEst (U : S) := localBound (G U) (good U).1 (good U).2.1 (good U).2.2
  let original (U : S) := atHeight {q ∈ hypersurface F | ∃ h : q ∈ linearPoints U.val,
    framePoint (b U) ⟨q,h⟩ ∈ offSurfaceLines (G U)} B
  have outside (U : S) : CardBound (original U) (V*(B/relMinimum U.val 1)^β) := by
    let μ := relMinimum U.val 1
    have r := U.property.1
    have pm : 0 < μ := zero_lt_one.trans_le (relMinimum_one_le _ (by decide) (by omega))
    have pb : 0 < B := by linarith
    have localPts := surface_bound_at_small_heights _ hH (localEst U).2 (T := c*B/μ) (by positivity)
    have pass := transfer U F 3 hf.1 (offSurfaceLines (G U)) B _ localPts
    refine pass.weaken (le_of_eq ?_)
    change H*(2*(c*B/μ))^β = V*(B/μ)^β
    rw [show 2*(c*B/μ) = (2*c)*(B/μ) by ring, Real.mul_rpow (by positivity) (div_nonneg pb.le pm.le)]
    ring
  let push (U : S) (W : Submodule K (Vec K 4)) := W.map (frameEmbedding (b U))
  let lines (U : S) := push U '' surfaceLines (G U)
  have num (U : S) : CardBound (lines U) H := by
    have l := (localEst U).1
    exact ⟨l.1.image _, (Nat.cast_le.mpr (Set.ncard_image_le l.1)).trans l.2⟩
  have rank (U : S) : ∀ W ∈ lines U, finrank K W = 2 := by
    rintro _ ⟨W, hw, rfl⟩
    exact (Submodule.equivMapOfInjective _ (frameEmbedding_injective (b U)) W).finrank_eq.symm.trans hw.1
  have three := ((off B D hb hD S small original outside).union (short B D hb hD)).union
    (long B D hb hD S small lines num rank)
  refine (three.subset ?_).weaken ?_
  · rintro q ⟨⟨onF,U,dim,smallU,regular,onU⟩,height⟩
    let u : S := ⟨U,dim,smallU,regular⟩
    let p : linearPoints u.val := ⟨q,onU⟩
    by_cases away : framePoint (b u) p ∈ offSurfaceLines (G u)
    · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨u, ⟨onF,onU,away⟩,height⟩))
    · change ¬∀ W ∈ surfaceLines (G u), framePoint (b u) p ∉ linearPoints W at away
      push Not at away
      obtain ⟨W, hw, inside⟩ := away
      have og := (framePoint_mem_subspace (b u) p W).mp inside
      have mem : push u W ∈ lines u := Set.mem_image_of_mem (push u) hw
      by_cases cut : planeHeight (push u W) ≤ D
      · exact Or.inl (Or.inr ⟨⟨push u W, rank u _ mem, cut, og⟩, height⟩)
      · exact Or.inr ⟨⟨u, push u W, mem, lt_of_not_ge cut, og⟩,height⟩
  · let X := D^(((m:ℝ)+(1-β/4))+η)*B^β
    let Y := D^((m:ℝ)+η)*(D+B^2)
    change P*X+Q*Y+R*Y ≤ max P (Q+R)*(X+Y)
    rw [add_assoc, ← add_mul, mul_add (max P (Q+R))]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left P (Q+R)) (by dsimp [X]; positivity))
      (mul_le_mul_of_nonneg_right (le_max_right P (Q+R)) (by dsimp [Y]; positivity))

end DimensionGrowth
