/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.SurfaceCountingInput
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.FanoLinearComponents
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! The contribution from small planes contained in a cubic fourfold, using the arithmetic
estimates on cubic surfaces. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private def parameterPiecePoints (K : Type) [Field K] [NumberField K]
    (F : Poly (Alg K) 6) (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (P : Ideal (Poly (Alg K) 216)) (B : ℝ) :=
  atHeight {x : Point K 6 | eval (extendVec (algebraMap K (Alg K)) x.rep) F = 0 ∧
    ∃ W : Vec K 9, planePluckerVector e (extendVec (algebraMap K (Alg K)) W) ∈ zeroLocus (Alg K) P ∧
      planeHeight (LinearMap.range (chartSectionMap e W)) ≤ B ∧ x ∈ linearPoints (LinearMap.range (chartSectionMap e W))} B

private theorem smallPlane_piece_bound (K : Type) [Field K] [NumberField K] (M : ℕ) (ε : ℝ) (hε : 0 < ε)
    (surfaces : ∀ δ, 2 ≤ δ → δ ≤ M → varietyEstimate K 215 δ (· = 2) (ε/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly (Alg K) 6), F.IsHomogeneous 3 → Irreducible F →
      ∀ (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (S : Set (Vec (Alg K) 9)) (P : Ideal (Poly (Alg K) 216)) (d δ : ℕ),
        vanishingIdeal (Alg K) (planePluckerCone e S) ≤ P → IsProjectiveIdeal P → DimDegree P d δ →
        d ≤ 2 → 0 < δ → δ ≤ M → X (planePivot e) ∉ P → ∀ B : ℝ, 1 ≤ B →
        CardBound (parameterPiecePoints K F e P B) (C*B^(4+ε)) := by
  have half : 0 < ε/2 := by linarith
  obtain ⟨A, posA, params⟩ := geometricParameter_height_count K 215 M (by decide) _ half surfaces
  obtain ⟨C, posC, count⟩ := shortPlaneChart_height_sum K A _ posA half
  obtain ⟨L, posL, lin⟩ := degreeOnePlucker_cubicPoints K
  refine ⟨max L C, posL.trans_le (le_max_left ..), ?_⟩
  intro F hom irr e S P d δ below prime degree dim pos small pivot B hB
  let ι := algebraMap K (Alg K)
  by_cases linear : d = 2 ∧ δ = 1
  · obtain ⟨rfl, rfl⟩ := linear
    obtain ⟨finite, bound⟩ := lin F hom irr e S P below prime degree pivot B hB
    refine ⟨finite.subset ?_, (Nat.cast_le.mpr (Set.ncard_le_ncard ?_ finite)).trans (bound.trans ?_)⟩
    · rintro x ⟨⟨onF, W, onP, _, hx⟩, height⟩
      exact ⟨⟨onF, extendVec ι W, onP, chartSection_extend ι e W _ ((chartSectionMap_range e W).le hx)⟩, height⟩
    · rintro x ⟨⟨onF, W, onP, _, hx⟩, height⟩
      exact ⟨⟨onF, extendVec ι W, onP, chartSection_extend ι e W _ ((chartSectionMap_range e W).le hx)⟩, height⟩
    · rw [← Real.rpow_natCast]
      exact mul_le_mul (le_max_left ..) (Real.rpow_le_rpow_of_exponent_le hB (by push_cast; linarith))
        (by positivity) (posL.le.trans (le_max_left ..))
  · let T := {W : Vec K 9 | planePluckerVector e (extendVec ι W) ∈ zeroLocus (Alg K) P}
    obtain ⟨finite, bound⟩ := count e T (fun R hR ↦ planeChart_parameters_atHeight K e P prime
      (params P d δ prime degree pos small dim (by omega) R hR)) B hB
    have sub : parameterPiecePoints K F e P B ⊆ atHeight {x : Point K 6 |
        ∃ W ∈ T, planeHeight (LinearMap.range (chartSectionMap e W)) ≤ B ∧
          x ∈ linearPoints (LinearMap.range (chartSectionMap e W))} B := by
      rintro x ⟨⟨_, W, hW, short, hx⟩, height⟩
      exact ⟨⟨W, hW, short, hx⟩, height⟩
    refine ⟨finite.subset sub, (Nat.cast_le.mpr (Set.ncard_le_ncard sub finite)).trans (bound.trans ?_)⟩
    rw [show 4+2*(ε/2) = 4+ε by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (zero_le_one.trans hB) _)

/-- Every K-point of height at most B on a contained rational plane of
relative Plücker height at most B. The cubic may have a point vertex,
and none of the parameter components needs to be defined over K. -/
theorem cubicFourfold_shortPlanePoints_of_surfaces (surfaces : EmbeddedSurfacePointBounds)
    (K : Type) [Field K] [NumberField K] (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly (Alg K) 6), F.IsHomogeneous 3 → Irreducible F →
      5 ≤ effective F → dimAtMost (singularCone F) 3 → ∀ B : ℝ, 1 ≤ B →
      CardBound (atHeight {q : Point K 6 | ∃ U : Submodule K (Vec K 6), finrank K U = 3 ∧
        planeHeight U ≤ B ∧ (∀ z ∈ baseSpace U, eval z F = 0) ∧ q ∈ linearPoints U} B) (C*B^(4+ε)) := by
  classical
  let ι := algebraMap K (Alg K)
  let Charts := Fin 3 ⊕ Fin 3 ≃ Fin 6
  obtain ⟨M, closures⟩ := cubicFourfold_parameterDegreeCover
  obtain ⟨C, pos, pieceBound⟩ := smallPlane_piece_bound K M ε hε (fun δ hd _ ↦
    surfaces K _ δ hd _ (half_pos hε))
  obtain ⟨D, posD, exceptional⟩ := properCubicFourfoldSection_height_count K 6935
  let L := (Fintype.card Charts : ℝ) * M * C
  have posL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨D+L, by linarith, ?_⟩
  intro F hom irr rank sing B hB
  obtain ⟨r, G, hr, small, hg, proper, covers⟩ := closures (Alg K) F hom irr rank sing
  let S (e : Charts) := cubicPlanesMeetingOpen F G e
  choose pieces total props cover using covers
  let T (e : Charts) := ⋃ i : Fin (pieces e).length, parameterPiecePoints K F e ((pieces e).get i).1 B
  have chart (e : Charts) : CardBound (T e) ((M:ℝ)*C*B^(4+ε)) := by
    let comp := pieces e
    let δs := comp.map (fun t ↦ t.2.2)
    have length : comp.length ≤ M := by
      have le := δs.length_nsmul_le_sum 1 (by
        intro a ha; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha; exact (props e _ ht).2.2.1)
      exact (by simpa [δs] using le : comp.length ≤ δs.sum).trans (total e)
    have each (i : Fin comp.length) : CardBound (parameterPiecePoints K F e (comp.get i).1 B) (C*B^(4+ε)) := by
      have mem := comp.get_mem i
      obtain ⟨below, prime, positive, degree, dim, pivot⟩ := props e _ mem
      have le : (comp.get i).2.2 ≤ δs.sum := List.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        _ (List.mem_map_of_mem mem)
      exact pieceBound F hom irr e (S e) _ _ _ below prime degree dim positive (le.trans (total e)) pivot B hB
    refine (cardBound_of_finite_cover (T e) _ (fun _ hx ↦ Set.mem_iUnion.mp hx) each).weaken ?_
    rw [Fintype.card_fin, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast length) (by positivity)
  let all := ⋃ e, T e
  have allBound : CardBound all (L*B^(4+ε)) := by
    have c := cardBound_of_finite_cover all T (fun _ hx ↦ Set.mem_iUnion.mp hx) chart
    simpa only [L, mul_assoc] using c
  let E := atHeight {q : Point K 6 | let x := extendVec ι q.rep; eval x F = 0 ∧ eval x G = 0} B
  have exc : CardBound E (D*B^4) := exceptional F G r hom irr hg hr small proper B hB
  have sub : atHeight {q : Point K 6 | ∃ U : Submodule K (Vec K 6), finrank K U = 3 ∧
      planeHeight U ≤ B ∧ (∀ z ∈ baseSpace U, eval z F = 0) ∧ q ∈ linearPoints U} B ⊆ E ∪ all := by
    rintro q ⟨⟨U, dim, short, contained, inside⟩, height⟩
    let x := extendVec ι q.rep
    have mem : x ∈ baseSpace U := Submodule.subset_span ⟨q.rep, inside, rfl⟩
    have onF := contained x mem
    by_cases onG : eval x G = 0
    · exact Or.inl ⟨⟨onF, onG⟩, height⟩
    · obtain ⟨e, W, eq, base⟩ := rationalPlane_chart U dim
      have hW : extendVec ι W ∈ S e := ⟨fun z hz ↦ contained z (base.ge hz), x, base.le mem, onG⟩
      let v := planePluckerVector e (extendVec ι W)
      have onCone : v ∈ planePluckerCone e (S e) := ⟨_, hW, 1, one_smul _ _⟩
      obtain ⟨t, ht, onP⟩ := (cover e v (planePluckerVector_ne_zero e (extendVec ι W))).mp
        (zeroLocus_vanishingIdeal_le _ onCone)
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
      exact Or.inr (Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨i,
        ⟨⟨onF, W, onP, eq ▸ short, eq ▸ inside⟩, height⟩⟩⟩)
  have finite := exc.1.union allBound.1
  refine ⟨finite.subset sub, (Nat.cast_le.mpr (Set.ncard_le_ncard sub finite)).trans ?_⟩
  calc
    _ ≤ (E.ncard : ℝ) + all.ncard := by exact_mod_cast Set.ncard_union_le E all
    _ ≤ D*B^4 + L*B^(4+ε) := add_le_add exc.2 allBound.2
    _ ≤ D*B^(4+ε) + L*B^(4+ε) := by
      rw [← Real.rpow_natCast]
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hB (by push_cast; linarith)) posD.le) _
    _ = _ := (add_mul ..).symm

theorem cubicFourfold_shortPlanePoints (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection)
    (cubic : Claim.cubicSurfaces) (quad : Claim.quadrics) (pub : Claim.publishedCounting)
    (K : Type) [Field K] [NumberField K] (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly (Alg K) 6), F.IsHomogeneous 3 → Irreducible F →
      5 ≤ effective F → dimAtMost (singularCone F) 3 → ∀ B : ℝ, 1 ≤ B →
      CardBound (atHeight {q : Point K 6 | ∃ U : Submodule K (Vec K 6), finrank K U = 3 ∧
        planeHeight U ≤ B ∧ (∀ z ∈ baseSpace U, eval z F = 0) ∧ q ∈ linearPoints U} B) (C*B^(4+ε)) :=
  cubicFourfold_shortPlanePoints_of_surfaces (embeddedSurfacePointBounds_of_published desc proj cubic quad pub) K ε hε

end DimensionGrowth
