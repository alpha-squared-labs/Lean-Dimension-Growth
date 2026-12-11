/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.RectangularPivot

/-! The rectangular estimate of the short vertex quotient count over every fixed number field. -/

public noncomputable section
open Module
namespace DimensionGrowth

private theorem supportedImage_count {K : Type} [Field K] [NumberField K] {m : ℕ}
    {S : Set (Vec K m)} {c u τ : ℝ} (hτ : 0 ≤ τ)
    (count : ∀ (e : Vec K m ≃ₗ[K] Vec K m) (W : ℝ), 1 ≤ W →
      CardBound (e '' S ∩ integralBox K m W) (c*W^(u+τ)))
    (e : Vec K m ≃ₗ[K] Vec K m) (T : Vec ℝ m) (j : Fin m) {W : ℝ} (hW : 1 ≤ W) :
    let I := Finset.univ.filter (fun i ↦ T j ≤ T i)
    CardBound ((e '' S) ∩ {y ∈ integralBox K m W | ∀ i, T i < T j → y i = 0})
      (max c (((3:ℝ)^finrank ℚ K)^m) * W^(min u (I.card:ℝ)+τ)) := by
  classical
  intro I
  let supported := (e '' S) ∩ {y ∈ integralBox K m W | ∀ i, T i < T j → y i = 0}
  by_cases small : u ≤ I.card
  · rw [min_eq_left small]
    exact ((count e W hW).subset (S := supported) (fun _ h ↦ ⟨h.1,h.2.1⟩)).weaken
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (zero_le_one.trans hW) _))
  rw [min_eq_right (le_of_not_ge small)]
  have grid := supportedIntegralBox_count K I hW
  refine (grid.subset (S := supported) (fun y h ↦ ⟨h.2.1, fun i outside ↦ h.2.2 i (by
    have : ¬T j ≤ T i := fun hi ↦ outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    exact lt_of_not_ge this)⟩)).weaken ?_
  rw [← Real.rpow_natCast W I.card]
  exact mul_le_mul (le_max_right ..) (Real.rpow_le_rpow_of_exponent_le hW (le_add_of_nonneg_right hτ))
    (Real.rpow_nonneg (zero_le_one.trans hW) _) (le_trans (by positivity) (le_max_right ..))

/-- Uniform square-box bounds in every K-linear coordinate system imply
the rectangular bound. Rational prime moduli work over every number field. -/
theorem rectangularCone_of_commonWidths : Claim.rectangularCone := by
  classical
  intro K _ _ m family u A hu hA _ common η hη
  let τ := η/((m:ℝ)+A+1)
  have htau : 0 < τ := div_pos hη (by positivity)
  have exponents : τ*m + A*τ ≤ η := by
    have eq : τ*((m:ℝ)+A+1) = η := div_mul_cancel₀ _ (by positivity)
    linarith only [eq,htau]
  obtain ⟨c, count⟩ := common τ htau
  let H := max c (((3:ℝ)^finrank ℚ K)^m)
  have hH : 1 ≤ H := (one_le_pow₀ (one_le_pow₀ (by norm_num))).trans (le_max_right ..)
  obtain ⟨M, hM, D, hD, choices⟩ := rectangularShearChoices K A τ htau
  let C := M^m*H*D^(u+τ)
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) hH) (Real.one_le_rpow hD (add_nonneg hu htau.le))
  refine ⟨(m+1:ℕ)*C,?_⟩
  intro S member T t B hB unit widths e
  have pb : 0 < B := by linarith
  have posT (i) : 1 ≤ T i := unit.trans (widths i).1
  let budget := B^η*t^u*∏ i, T i/t
  have base : 1 ≤ budget := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) hη.le) (Real.one_le_rpow unit hu))
    (Finset.one_le_prod₀ fun i _ ↦ (one_le_div (zero_lt_one.trans_le unit)).mpr (widths i).1)
  have pivot (j : Fin m) : CardBound (rectangularPivot (e '' S) T j) (C*budget) := by
    let R := T j
    let I := Finset.univ.filter (fun i ↦ R ≤ T i)
    let v := min u (I.card:ℝ)
    let Φ := ∏ i, max 1 (T i/R)
    have hr : 0 < R := zero_lt_one.trans_le (posT j)
    choose V number nonzero shear using fun i ↦
      choices B R (max R (T i)) hB (posT j) (le_max_left ..) (widths j).2
    have W : 1 ≤ D*R := one_le_mul_of_one_le_of_one_le hD (posT j)
    have covered := rectangularPivotCover S e T j V (zero_le_one.trans W)
      (le_mul_of_one_le_left hr.le hD) nonzero
      (fun i x z hx ↦ shear i x z ⟨hx.1, fun w ↦ (hx.2 w).trans (le_max_right ..)⟩)
      (fun f ↦ supportedImage_count htau.le (count S member) f T j W)
    have ratios (i) : max R (T i)/R = max 1 (T i/R) := by
      rcases le_total (T i) R with h|h
      · rw [max_eq_left h, div_self hr.ne', max_eq_left ((div_le_one hr).mpr h)]
      · rw [max_eq_right h, max_eq_right ((one_le_div hr).mpr h)]
    have params : (∏ i, ((V i).card:ℝ)) ≤ M^m*(B^τ)^m*Φ := calc
      _ ≤ ∏ i, ((M*B^τ)*max 1 (T i/R)) := Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
        (fun i _ ↦ by rw [← ratios]; exact number i)
      _ = _ := by rw [Finset.prod_mul_distrib,Fin.prod_const,mul_pow]
    have powers : (D*R)^(v+τ) ≤ D^(u+τ)*R^v*R^τ := by
      rw [Real.mul_rpow (zero_le_one.trans hD) hr.le, Real.rpow_add hr, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hD (add_le_add (min_le_left ..) (le_refl τ)))
        (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hr.le _))
    have losses : (B^τ)^m*R^τ ≤ B^η := calc
      _ ≤ (B^τ)^m*(B^A)^τ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hr.le (widths j).2 htau.le) (pow_nonneg (Real.rpow_nonneg pb.le _) _)
      _ = B^(τ*m + A*τ) := by rw [← Real.rpow_mul_natCast pb.le, ← Real.rpow_mul pb.le, ← Real.rpow_add pb]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) exponents
    have geom := rectangularWidthBudget T unit (widths j).1 (fun i ↦ (widths i).1) (u := u)
    refine covered.weaken ?_
    change (∏ i, ((V i).card:ℝ))*(H*(D*R)^(v+τ)) ≤ C*budget
    calc
      _ ≤ (M^m*(B^τ)^m*Φ)*(H*(D^(u+τ)*R^v*R^τ)) := mul_le_mul params
        (mul_le_mul_of_nonneg_left powers (zero_le_one.trans hH))
        (mul_nonneg (zero_le_one.trans hH) (Real.rpow_nonneg (zero_le_one.trans W) _))
        ((Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _).trans params)
      _ = C*((B^τ)^m*R^τ)*(R^v*Φ) := by dsimp only [C]; ring
      _ ≤ C*B^η*(t^u*∏ i, T i/t) := mul_le_mul
        (mul_le_mul_of_nonneg_left losses (zero_le_one.trans hC)) geom
        (mul_nonneg (Real.rpow_nonneg hr.le _) (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_left ..))) (by positivity)
      _ = _ := by dsimp only [budget]; ring
  let pieces : Option (Fin m) → Set (Vec K m) := fun j ↦ j.elim {0} (rectangularPivot (e '' S) T)
  have each (j) : CardBound (pieces j) (C*budget) := by
    cases j with
    | some j => exact pivot j
    | none => exact ⟨Set.finite_singleton _, by
        change (({(0:Vec K m)} : Set _).ncard:ℝ) ≤ _
        simpa using one_le_mul_of_one_le_of_one_le hC base⟩
  have result := cardBound_of_finite_cover (e '' S ∩ rectBox T) pieces (fun x hx ↦ by
    by_cases zero : x = 0
    · exact ⟨none, zero⟩
    let active := Finset.univ.filter (fun i ↦ x i ≠ 0)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp zero
    obtain ⟨j, mem, minimal⟩ := active.exists_min_image T ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    refine ⟨some j, hx, (Finset.mem_filter.mp mem).2, ?_⟩
    intro i short
    by_contra nz
    exact short.not_ge (minimal i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩))) each
  simpa only [Fintype.card_option, Fintype.card_fin, budget, mul_assoc] using result

end DimensionGrowth
