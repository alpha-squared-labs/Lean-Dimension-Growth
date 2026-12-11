/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.ShortCubicSpaces
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.LinearPointHeights
import Mathlib.Data.Set.Card.Arithmetic

/-! Price a family of dyadic height shells of contained three-spaces on
the sixfold. At the original B^(4/7) cutoff, a shell count O(B^η H^(9/2))
suffices, including equality at the endpoint exponent. -/

public noncomputable section
open Module
namespace DimensionGrowth

theorem sixfold_candidateHeightSum (K : Type) [Field K] [NumberField K] {A : ℝ} (hA : 1 ≤ A) :
    ∃ c > (0:ℝ), ∀ (a B η : ℝ), 0 < a → 1 ≤ B →
      ∀ S : ℝ → Set (Submodule K (Vec K 8)), let R := A*B^(4/7:ℝ)
      (∀ H ≥ (1:ℝ), H ≤ R → CardBound (S H) (a*B^η*H^(9/2:ℝ))) →
      (∀ H ≥ (1:ℝ), ∀ W ∈ S H, finrank K W = 4 ∧ H ≤ planeHeight W) →
      CardBound (atHeight {p : Point K 8 | ∃ j : ℕ, (2:ℝ)^j ≤ R ∧ ∃ W ∈ S (2^j), p.rep ∈ W} B)
        (c*a*B^(6+η)) := by
  classical
  obtain ⟨u,hu,linear⟩ := linearSpacePoint_height_count K 8 3
  let c := 2*u*(A+1)*A^(7/2:ℝ)
  have pc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,pc,?_⟩
  intro a B η ha hB S R number ranks
  have pb := zero_lt_one.trans_le hB
  have pr : 1 ≤ R := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow hB (by norm_num))
  have limit : R ≤ A*B := mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hB (by norm_num : (4/7:ℝ) ≤ 1)).trans_eq (Real.rpow_one B)) (zero_le_one.trans hA)
  obtain ⟨m,lo,hi⟩ := exists_nat_pow_near pr (by norm_num : (1:ℝ) < 2)
  let H (i : Fin (m+1)) := (2:ℝ)^i.val
  let v := a*B^η*u*(A+1)*B^4*R^(5/2:ℝ)
  let points (i : Fin (m+1)) := atHeight {p : Point K 8 | ∃ W ∈ S (H i), p.rep ∈ W} B
  have each (i : Fin (m+1)) : CardBound (points i) (H i*v) := by
    have hH : 1 ≤ H i := one_le_pow₀ (by norm_num)
    have pH := zero_lt_one.trans_le hH
    have small : H i ≤ R := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_of_lt_succ i.isLt)).trans lo
    have side : B^3 ≤ A*B^4/H i := (le_div_iff₀ pH).mpr (calc
      _ ≤ B^3*(A*B) := mul_le_mul_of_nonneg_left (small.trans limit) (by positivity)
      _ = _ := by ring)
    let pts (W : S (H i)) := atHeight (linearPoints W.val) B
    have per (W : S (H i)) : CardBound (pts W) (u*((A+1)*B^4/H i)) := by
      obtain ⟨rk,large⟩ := ranks (H i) hH W.val W.property
      apply (linear W.val rk B hB).weaken
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hu)
      calc
        _ ≤ A*B^4/H i+B^4/H i := add_le_add side (div_le_div_of_nonneg_left (by positivity) pH large)
        _ = _ := by ring
    have cover (p) (hp : p ∈ points i) : ∃ W : S (H i), p ∈ pts W := by
      obtain ⟨⟨W,member,inside⟩,ht⟩ := hp
      exact ⟨⟨W,member⟩,inside,ht⟩
    apply (cardBound_of_set_cover (number _ hH small) _ pts cover (by positivity) per).weaken
    have split : H i^(9/2:ℝ) = (H i)^2*H i^(5/2:ℝ) := by
      rw [show (9/2:ℝ) = 2+5/2 by norm_num,Real.rpow_add pH,Real.rpow_ofNat]
    rw [split]
    calc
      _ = H i*(a*B^η*u*(A+1)*B^4)*H i^(5/2:ℝ) := by field_simp
      _ ≤ H i*(a*B^η*u*(A+1)*B^4)*R^(5/2:ℝ) := by gcongr
      _ = _ := by dsimp only [v]; ring
  let T := atHeight {p : Point K 8 | ∃ j : ℕ, (2:ℝ)^j ≤ R ∧ ∃ W ∈ S (2^j), p.rep ∈ W} B
  have sub : T ⊆ ⋃ i, points i := by
    rintro p ⟨⟨j,jr,W,mem,inside⟩,ht⟩
    have jm : j < m+1 := by
      by_contra! ge
      exact hi.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ge).trans jr)
    exact Set.mem_iUnion.mpr ⟨⟨j,jm⟩,⟨W,mem,inside⟩,ht⟩
  have fin := Set.finite_iUnion (fun i ↦ (each i).1)
  have mass : (∑ i, H i) ≤ 2*R := (dyadicWidths_sum_le m).trans (by gcongr)
  have rpow : R*R^(5/2:ℝ) = A^(7/2:ℝ)*B^2 := by
    calc
      R*R^(5/2:ℝ) = R^(7/2:ℝ) := by
        rw [show (7/2:ℝ) = 1+5/2 by norm_num, Real.rpow_add (zero_lt_one.trans_le pr),Real.rpow_one]
      _ = _ := by dsimp only [R]; rw [Real.mul_rpow (zero_le_one.trans hA) (Real.rpow_nonneg pb.le _),
        ← Real.rpow_mul pb.le, show (4/7:ℝ)*(7/2) = 2 by norm_num,Real.rpow_ofNat]
  refine ⟨fin.subset sub,?_⟩
  calc
    (T.ncard:ℝ) ≤ ∑ i, ((points i).ncard:ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard sub fin).trans (Set.ncard_iUnion_le_of_fintype points)
    _ ≤ ∑ i, H i*v := Finset.sum_le_sum fun i _ ↦ (each i).2
    _ = (∑ i, H i)*v := (Finset.sum_mul ..).symm
    _ ≤ 2*R*v := mul_le_mul_of_nonneg_right mass (by dsimp only [v]; positivity)
    _ = (2*u*(A+1))*a*(B^4*B^η)*(R*R^(5/2:ℝ)) := by dsimp only [v]; ring
    _ = c*a*B^(6+η) := by rw [rpow,Real.rpow_add pb 6 η,Real.rpow_ofNat]; dsimp only [c]; ring

end DimensionGrowth
