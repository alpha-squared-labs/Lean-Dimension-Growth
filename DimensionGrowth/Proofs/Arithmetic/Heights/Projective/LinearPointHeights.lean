/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.LineCount

/-! The two terms in the point count on a plane of Plücker height R,
used for the linear components of fourfold sections in the cubic fourfold count. -/

public noncomputable section
open Module
open scoped BigOperators
namespace DimensionGrowth

theorem subspaceBox_height_count (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (U : Submodule K (Vec K n)) (r : ℕ), finrank K U = r+1 → ∀ x B, 1 ≤ B →
      CardBound (translateSet U x ∩ integralBox K n B) (C*(B^r + B^(r+1)/planeHeight U)) := by
  obtain ⟨D, hD, bounds⟩ := latticeHeightAndPacking K n
  refine ⟨D^2, one_le_pow₀ hD, ?_⟩
  intro U r rank x B hB
  obtain ⟨height, pack⟩ := bounds U
  have box := pack x B hB
  rw [rank] at height box
  let μ (i : Fin (r+1)) := relMinimum U (i.val+1)
  let P := ∏ i, μ i
  let J := planeHeight U
  have hJ : 0 < J := Height.mulHeight_pos _
  have unit (i : Fin (r+1)) : 1 ≤ μ i := relMinimum_one_le U (by omega) (by omega)
  have ppos : 0 < P := Finset.prod_pos fun i _ ↦ zero_lt_one.trans_le (unit i)
  change J ≤ D*P at height
  change CardBound _ (D * ∏ i, max 1 (B/μ i)) at box
  apply box.weaken
  by_cases last : μ (Fin.last r) ≤ B
  · have above (i : Fin (r+1)) : μ i ≤ B := (relMinimum_mono U (by dsimp [μ]; omega : i.val+1 ≤ (Fin.last r).val+1)
        (by rw [rank]; simp)).trans last
    have activate (i) : max 1 (B/μ i) = B/μ i :=
      max_eq_right ((one_le_div (zero_lt_one.trans_le (unit i))).mpr (above i))
    calc
      _ = D*B^(r+1)/P := by simp only [activate, Finset.prod_div_distrib, Fin.prod_const, P, mul_div_assoc]
      _ ≤ D^2*(B^(r+1)/J) := (div_le_iff₀ ppos).mpr (calc
        D*B^(r+1) = (D*B^(r+1)/J)*J := (div_mul_cancel₀ _ hJ.ne').symm
        _ ≤ (D*B^(r+1)/J)*(D*P) := mul_le_mul_of_nonneg_left height (by positivity)
        _ = _ := by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg (zero_le_one.trans hB) _)) (sq_nonneg D)
  · have inactive : max 1 (B/μ (Fin.last r)) = 1 :=
      max_eq_left ((div_le_one (zero_lt_one.trans_le (unit _))).mpr (le_of_not_ge last))
    have rest : (∏ i : Fin r, max 1 (B / μ i.castSucc)) ≤ B^r := by
      rw [← Fin.prod_const (n := r) B]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans (le_max_left ..))
        (fun i _ ↦ max_le hB (div_le_self (zero_le_one.trans hB) (unit i.castSucc)))
    rw [Fin.prod_univ_castSucc, inactive, mul_one]
    exact mul_le_mul (by nlinarith : D ≤ D^2)
      (rest.trans (le_add_of_nonneg_right (by positivity)))
      (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_left ..)) (sq_nonneg D)

/-- For a vector subspace of rank r+1 the two terms count the cases
where the integral box misses or attains the last independent direction.
In rank three this gives B² + B³/J for a projective plane of height J. -/
theorem linearSpacePoint_height_count (K : Type) [Field K] [NumberField K] (n r : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ U : Submodule K (Vec K n), finrank K U = r+1 → ∀ B : ℝ, 1 ≤ B →
      CardBound (atHeight (linearPoints U) B) (C*(B^r + B^(r+1)/planeHeight U)) := by
  classical
  obtain ⟨c, _, balanced⟩ := balancedRepresentative K
  obtain ⟨D, hD, count⟩ := subspaceBox_height_count K n
  let A := max 1 c
  have hA : 1 ≤ A := le_max_left ..
  refine ⟨D * A^(r+1), one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hA), ?_⟩
  intro U rank B hB
  choose a nz width using balanced n
  let z (p : Point K n) := a p • p.rep
  have nonzero (p) : z p ≠ 0 := smul_ne_zero (nz p) p.rep_ne_zero
  have project (p) : Projectivization.mk K (z p) (nonzero p) = p :=
    ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨a p,rfl⟩).trans p.mk_rep
  have inj : Function.Injective z := by
    intro p q h
    rw [← project p, ← project q]
    congr 1
  have into : Set.MapsTo z (atHeight (linearPoints U) B) (translateSet U 0 ∩ integralBox K n (A*B)) := by
    intro p hp
    refine ⟨by simpa only [translateSet, Set.mem_ofPred_eq, sub_zero] using U.smul_mem (a p) hp.1,
      (width p).1, fun i v ↦ ((width p).2 i v).trans ?_⟩
    exact mul_le_mul (le_max_right ..) hp.2 p.mulHeight_pos.le (zero_le_one.trans hA)
  have box := count U r rank 0 _ (one_le_mul_of_one_le_of_one_le hA hB)
  refine ⟨atHeight_finite _ _, (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn z into inj.injOn box.1)).trans
    (box.2.trans ?_)⟩
  have le := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (Nat.le_succ r)) (pow_nonneg (zero_le_one.trans hB) r)
  rw [mul_pow, mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hD)
  rw [mul_add, ← mul_div_assoc]
  exact add_le_add_left le _

end DimensionGrowth
