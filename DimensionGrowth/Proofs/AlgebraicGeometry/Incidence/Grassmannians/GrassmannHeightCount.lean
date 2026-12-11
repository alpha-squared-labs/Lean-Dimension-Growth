/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldSectionHeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights

/-! An ambient count of rational subspaces of bounded relative Plücker
height. For the rank-two and rank-four families in six coordinates this
gives O(D^(6+η)). -/

public noncomputable section
open Module
namespace DimensionGrowth

theorem ambientFrameWidths_count (K : Type) [Field K] [NumberField K] (n r : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ L : Fin r → ℝ, (∀ i, 1 ≤ L i) →
      CardBound {U : Submodule K (Vec K n) | ∃ z : Fin r → Vec K n,
        Submodule.span K (Set.range z) = U ∧ ∀ i, z i ∈ integralBox K n (L i)} (C*(∏ i, L i)^n) := by
  let N := r*n
  let E := Alg K
  let chart : Chart E N := ⟨[], []⟩
  have complexityAll : complexity (Set.univ : Set (Vec E N)) (N+1) :=
    ⟨by omega, [chart], by simp, by simp [chart, Chart.bounded], by simp [chart, Chart.carrier]⟩
  obtain ⟨C, pos, frames⟩ := integralFrameGrid K (N+1) r n
  refine ⟨C, pos, ?_⟩
  intro L unit
  have dim : dimAtMost (Set.univ : Set (Vec E N)) ((r:ℤ)*n-0) :=
    Or.inr ⟨N, affineDim_univ N, by simp [N]⟩
  have grid := frames Set.univ 0 1 L (Nat.zero_le _) le_rfl unit complexityAll dim
  let span (z : Fin r → Vec K n) := Submodule.span K (Set.range z)
  have finite := grid.1.image span
  have sub : {U : Submodule K (Vec K n) | ∃ z : Fin r → Vec K n,
      span z = U ∧ ∀ i, z i ∈ integralBox K n (L i)} ⊆
      span '' {z | geometricFrame z ∈ Set.univ ∧ ∀ i, z i ∈ integralBox K n (L i)} :=
    fun _ ⟨z, eq, sizes⟩ ↦ ⟨z, ⟨Set.mem_univ _, sizes⟩, eq⟩
  refine ⟨finite.subset sub, ?_⟩
  exact (Nat.cast_le.mpr ((Set.ncard_le_ncard sub finite).trans (Set.ncard_image_le grid.1))).trans
    (by simpa using grid.2)

/-- Simultaneous dyadic intervals for all relative minima of subspaces of
height at most D. The first width is the smallest, the product is O(D),
and each minimum is at least a quarter of the corresponding width. -/
theorem shortSubspace_minimumWidthCover (K : Type) [Field K] [NumberField K] (n r : ℕ)
    (hr : 0 < r) (η : ℝ) (hη : 0 < η) :
    ∃ A ≥ (1 : ℝ), ∀ D : ℝ, 1 ≤ D → ∃ (m : ℕ) (L : Fin m → Fin r → ℝ),
      (m:ℝ) ≤ A*D^η ∧ (∀ j, (∀ i, 1 ≤ L j i) ∧
        (∀ i, L j ⟨0, hr⟩ ≤ L j i) ∧ (∏ i, L j i) ≤ A*D) ∧
      ∀ (U : Submodule K (Vec K n)), finrank K U = r → planeHeight U ≤ D →
        ∃ j, ∀ i, L j i ≤ 4*relMinimum U (i.val+1) ∧ 2*relMinimum U (i.val+1) ≤ L j i := by
  classical
  obtain ⟨c, hc, minima⟩ := minimaProduct_le_planeHeight K n
  let M := max 1 c
  have hM : 1 ≤ M := le_max_left ..
  let θ := η/r
  have rt : (0:ℝ) < r := by exact_mod_cast hr
  have hp : 0 < θ := div_pos hη rt
  let l := 1/(θ*Real.log 2)+1
  have pl : 0 < l := by dsimp [l]; positivity
  let A := max ((4:ℝ)^r*M) (l^r*M^η)
  have hA : 1 ≤ A := (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hM).trans (le_max_left ..)
  refine ⟨A, hA, ?_⟩
  intro D hD
  let H := M*D
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hM hD
  obtain ⟨m, low, high⟩ := exists_nat_pow_near hH (by norm_num : (1:ℝ) < 2)
  let μ (U : Submodule K (Vec K n)) (i : Fin r) := relMinimum U (i.val+1)
  let R (j : Fin (m+1)) := (2:ℝ)^j.val
  let bin (e : Fin r → Fin (m+1)) (U : Submodule K (Vec K n)) :=
    ∀ i, R (e i) ≤ μ U i ∧ μ U i < 2*R (e i)
  let E := {e : Fin r → Fin (m+1) // ∃ U : Submodule K (Vec K n),
    finrank K U = r ∧ planeHeight U ≤ D ∧ bin e U}
  let first : Fin r := ⟨0,hr⟩
  let w (e : E) (i : Fin r) := 4*max (R (e.val first)) (R (e.val i))
  let ord := Fintype.equivFin E
  have total (U : Submodule K (Vec K n)) (dim : finrank K U = r) (height : planeHeight U ≤ D) :
      (∏ i, μ U i) ≤ H := by
    have h := minima U
    rw [dim] at h
    exact h.trans (mul_le_mul (le_max_right ..) height (Height.mulHeight_pos _).le (zero_le_one.trans hM))
  have unit (j) : 1 ≤ R j := one_le_pow₀ (by norm_num)
  have fits (e : E) (U : Submodule K (Vec K n)) (dim : finrank K U = r) (sizes : bin e.val U) (i : Fin r) :
      max (R (e.val first)) (R (e.val i)) ≤ μ U i ∧ 2*μ U i ≤ w e i := by
    have mono : μ U first ≤ μ U i := relMinimum_mono U (by change 0+1 ≤ i.val+1; omega) (by omega)
    exact ⟨max_le ((sizes first).1.trans mono) (sizes i).1, by
      dsimp only [w]; linarith [(sizes i).2, le_max_right (R (e.val first)) (R (e.val i))]⟩
  refine ⟨_, fun j ↦ w (ord.symm j), ?_, ?_, ?_⟩
  · have levels := dyadicLevels_bound hH hp low
    have card := Fintype.card_subtype_le (fun e : Fin r → Fin (m+1) ↦ ∃ U : Submodule K (Vec K n),
      finrank K U = r ∧ planeHeight U ≤ D ∧ bin e U)
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at card
    calc
      (Fintype.card E : ℝ) ≤ ((m:ℝ)+1)^r := by exact_mod_cast card
      _ ≤ (l*H^θ)^r := pow_le_pow_left₀ (by positivity) levels r
      _ = (l^r*M^η)*D^η := by
        rw [mul_pow, ← Real.rpow_mul_natCast (zero_le_one.trans hH), show θ*(r:ℝ) = η from div_mul_cancel₀ η rt.ne',
          show H = M*D from rfl, Real.mul_rpow (zero_le_one.trans hM) (zero_le_one.trans hD)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (zero_le_one.trans hD) _)
  · intro j
    let e := ord.symm j
    obtain ⟨U, dim, height, sizes⟩ := e.property
    refine ⟨fun i ↦ one_le_mul_of_one_le_of_one_le (by norm_num) ((unit _).trans (le_max_right ..)), ?_, ?_⟩
    · intro i
      change w e first ≤ w e i
      simp only [w, max_self]
      exact mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num)
    · change (∏ i, 4 * max (R (e.val first)) (R (e.val i))) ≤ A * D
      rw [Finset.prod_mul_distrib, Fin.prod_const]
      calc
        _ ≤ 4^r * H := mul_le_mul_of_nonneg_left ((Finset.prod_le_prod₀ (fun i _ ↦
          (zero_le_one.trans (unit _)).trans (le_max_right ..)) (fun i _ ↦ (fits e U dim sizes i).1)).trans
          (total U dim height)) (by positivity)
        _ ≤ _ := (mul_assoc _ M D).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left ..) (zero_le_one.trans hD))
  · intro U dim height
    have ones (i : Fin r) : 1 ≤ μ U i := relMinimum_one_le U (by omega) (by omega)
    choose j lo hi using fun i ↦ exists_nat_pow_near (ones i) (by norm_num : (1:ℝ) < 2)
    have level (i : Fin r) : j i < m+1 := by
      by_contra! ge
      have le : μ U i ≤ ∏ t, μ U t := by
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
        exact le_mul_of_one_le_left (zero_le_one.trans (ones i)) (Finset.one_le_prod₀ (fun t _ ↦ ones t))
      exact high.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ge).trans ((lo i).trans (le.trans (total U dim height))))
    let e : E := ⟨fun i ↦ ⟨j i, level i⟩, U, dim, height, fun i ↦ ⟨lo i, by simpa only [R, pow_succ'] using hi i⟩⟩
    have sizes : bin e.val U := fun i ↦ ⟨lo i, by simpa only [e, R, pow_succ'] using hi i⟩
    refine ⟨ord e, fun i ↦ ?_⟩
    change w (ord.symm (ord e)) i ≤ 4*μ U i ∧ 2*μ U i ≤ w (ord.symm (ord e)) i
    rw [Equiv.symm_apply_apply]
    exact ⟨mul_le_mul_of_nonneg_left (fits e U dim sizes i).1 (by norm_num), (fits e U dim sizes i).2⟩

/-- The minimum vectors give an independent frame in any set of widths
which dominate twice the corresponding relative minima. -/
theorem frame_of_minimumWidths {K : Type} [Field K] [NumberField K] {n r : ℕ}
    (U : Submodule K (Vec K n)) (dim : finrank K U = r) (L : Fin r → ℝ)
    (large : ∀ i, 2*relMinimum U (i.val+1) ≤ L i) :
    ∃ z : Fin r → Vec K n, LinearIndependent K z ∧ Submodule.span K (Set.range z) = U ∧
      ∀ i, z i ∈ integralBox K n (L i) := by
  obtain ⟨b, box⟩ := relativeMinimumBasis U
  let c := b.reindex (finCongr dim)
  refine ⟨fun i ↦ (c i : Vec K n), c.linearIndependent.map' U.subtype U.ker_subtype,
    subspaceBasis_span c, fun i ↦ ?_⟩
  have hb : (c i : Vec K n) ∈ integralBox K n (2*relMinimum U (i.val+1)) := by
    simpa only [c, Basis.reindex_apply, finCongr_symm, finCongr_apply, Fin.val_cast] using box ((finCongr dim).symm i)
  exact ⟨hb.1, fun j v ↦ (hb.2 j v).trans (large i)⟩

/-- Uniform over all positive-rank subspaces, with the constants
chosen before the height cutoff. -/
theorem ambientSubspaces_height_count (K : Type) [Field K] [NumberField K] (n r : ℕ) (hr : 0 < r)
    (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 1 ≤ D →
    CardBound {U : Submodule K (Vec K n) | finrank K U = r ∧ planeHeight U ≤ D} (C*D^((n:ℝ)+η)) := by
  classical
  obtain ⟨A, hA, cover⟩ := shortSubspace_minimumWidthCover K n r hr η hη
  obtain ⟨c, hc, frames⟩ := ambientFrameWidths_count K n r
  refine ⟨A*(c*A^n), by positivity, ?_⟩
  intro D hD
  obtain ⟨m, L, count, widths, bins⟩ := cover D hD
  let members (j : Fin m) := {U : Submodule K (Vec K n) | ∃ z : Fin r → Vec K n,
    Submodule.span K (Set.range z) = U ∧ ∀ i, z i ∈ integralBox K n (L j i)}
  have each (j) : CardBound (members j) (c*(A*D)^n) := (frames _ (widths j).1).weaken
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ ↦ zero_le_one.trans ((widths j).1 i)))
      (widths j).2.2 n) (zero_le_one.trans hc))
  refine (cardBound_of_finite_cover _ members ?_ each).weaken ?_
  · rintro U ⟨dim, small⟩
    obtain ⟨j, fits⟩ := bins U dim small
    obtain ⟨z, _, span, size⟩ := frame_of_minimumWidths U dim _ (fun i ↦ (fits i).2)
    exact ⟨j, z, span, size⟩
  · rw [Fintype.card_fin]
    calc
      _ ≤ (A*D^η)*(c*(A*D)^n) := mul_le_mul_of_nonneg_right count (by positivity)
      _ = _ := by rw [Real.rpow_add (zero_lt_one.trans_le hD), Real.rpow_natCast, mul_pow]; ring

end DimensionGrowth
