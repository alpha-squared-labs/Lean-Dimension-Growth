/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannHeightCount
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeGenerators
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima
import Mathlib.Algebra.BigOperators.Fin

/-! The two lists of admissible normal indices in the short-section counts in dimensions five
through seven. The smaller of the two products controls the height only when a suitable section
can be chosen in both families. Indices below are zero-based. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Matrix
namespace DimensionGrowth

/-- Twice the ordered relative minimum of the marked point's annihilator. -/
def pointNormalWidth {K : Type} [Field K] [NumberField K] {m : ℕ} (p : Point K (m+1)) (i : Fin m) : ℝ :=
  2*relMinimum (coordinateAnnihilator (K ∙ p.rep)) (i.val+1)

/-- One ordered minimum frame of the annihilator, shared by both lists.
Its width product is bounded directly in terms of the original point height. -/
theorem pointAnnihilator_orderedFrame (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ p : Point K (m+1), let L := pointNormalWidth p
      ∃ z : Fin m → Vec K (m+1),
      LinearIndependent K z ∧ Submodule.span K (Set.range z) = coordinateAnnihilator (K ∙ p.rep) ∧
      Monotone L ∧ (∀ i, 1 ≤ L i ∧ z i ∈ integralBox K (m+1) (L i)) ∧
      (∏ i, L i) ≤ C*p.mulHeight := by
  classical
  obtain ⟨c,hc,minima⟩ := lattice K (m+1)
  refine ⟨2^m*c,one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hc,?_⟩
  intro p
  let U := coordinateAnnihilator (K ∙ p.rep)
  have rank : finrank K U = m := by
    have eq := coordinateAnnihilator_rank (K ∙ p.rep)
    rw [finrank_span_singleton p.rep_ne_zero] at eq
    dsimp only [U]; omega
  let L (i : Fin m) := 2*relMinimum U (i.val+1)
  obtain ⟨z,ind,span,box⟩ := frame_of_minimumWidths U rank L (fun _ ↦ le_rfl)
  change ∃ z, LinearIndependent K z ∧ Submodule.span K (Set.range z) = U ∧ Monotone L ∧
    (∀ i, 1 ≤ L i ∧ z i ∈ integralBox K (m+1) (L i)) ∧ (∏ i, L i) ≤ 2^m*c*p.mulHeight
  refine ⟨z,ind,span,fun i j hij ↦ mul_le_mul_of_nonneg_left
    (relMinimum_mono U (by have := hij; omega) (by omega)) (by norm_num),?_,?_⟩
  · intro i
    exact ⟨one_le_mul_of_one_le_of_one_le (by norm_num) (relMinimum_one_le U (by omega) (by omega)),box i⟩
  · have bound := (minima U).2.1
    rw [rank] at bound
    change (∏ i : Fin m, relMinimum U (i.val+1)) ≤ c*planeHeight (coordinateAnnihilator (K ∙ p.rep)) at bound
    rw [coordinateAnnihilator_height,planeHeight_pointSpan] at bound
    simp only [L,Finset.prod_mul_distrib,Fin.prod_const]
    exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans_eq (mul_assoc ..).symm

def pairedFlagWidthBound {m r : ℕ} (I J : Fin r → Fin m) (q : ℝ) : Prop :=
  ∀ L : Fin m → ℝ, (∀ i, 1 ≤ L i) → Monotone L →
    min (∏ i, L (I i)) (∏ i, L (J i)) ≤ (∏ i, L i)^q

private theorem minProduct_flagBound {a b P Z q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hP : 0 < P)
    (pair : a*b = P*Z) (extra : Z ≤ P^(2*q-1)) : min a b ≤ P^q := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.rpow_nonneg hP.le _)
  calc
    (min a b)^2 ≤ a*b := by rw [sq]; exact mul_le_mul (min_le_left ..) (min_le_right ..) (le_min ha hb) ha
    _ ≤ P*P^(2*q-1) := pair.trans_le (mul_le_mul_of_nonneg_left extra hP.le)
    _ = (P^q)^2 := by
      nth_rw 1 [← Real.rpow_one P]
      rw [← Real.rpow_add hP,← Real.rpow_mul_natCast hP.le]; congr 1; push_cast; ring

/-- Lists (1,4,5) and (2,3,6) in seven variables. -/
theorem fivefoldFlag_widths : pairedFlagWidthBound (m := 6) ![0,3,4] ![1,2,5] (1/2) := by
  intro L unit _
  have pos (i) := zero_lt_one.trans_le (unit i)
  apply minProduct_flagBound (Z := 1) (Finset.prod_nonneg fun _ _ ↦ (pos _).le)
    (Finset.prod_nonneg fun _ _ ↦ (pos _).le) (Finset.prod_pos (fun i _ ↦ pos i))
  · rw [Fin.prod_univ_three,Fin.prod_univ_three,Fin.prod_univ_six]; dsimp; ring
  · norm_num

/-- Lists (1,2,5,6) and (1,3,4,7) in eight variables. -/
theorem sixfoldFlag_widths : pairedFlagWidthBound (m := 7) ![0,1,4,5] ![0,2,3,6] (4/7) := by
  intro L unit order
  have pos (i) := zero_lt_one.trans_le (unit i)
  have pp := Finset.prod_pos (s := Finset.univ) (fun i _ ↦ pos i)
  apply minProduct_flagBound (Z := L 0) (Finset.prod_nonneg fun _ _ ↦ (pos _).le)
    (Finset.prod_nonneg fun _ _ ↦ (pos _).le) pp
  · rw [Fin.prod_univ_four,Fin.prod_univ_four,Fin.prod_univ_seven]; dsimp; ring
  · rw [show 2*(4/7:ℝ)-1 = (7:ℝ)⁻¹ by norm_num,Real.le_rpow_inv_iff_of_pos (pos 0).le pp.le (by norm_num),
      Real.rpow_ofNat]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin 7 ↦ L 0)
      (g := L) (fun _ _ ↦ (pos 0).le) (fun i _ ↦ order (Fin.zero_le i))

/-- Lists (1,2,3,6,7) and (1,2,4,5,8) in nine variables. -/
theorem sevenfoldFlag_widths : pairedFlagWidthBound (m := 8) ![0,1,2,5,6] ![0,1,3,4,7] (5/8) := by
  intro L unit order
  have pos (i) := zero_lt_one.trans_le (unit i)
  have pp := Finset.prod_pos (s := Finset.univ) (fun i _ ↦ pos i)
  apply minProduct_flagBound (Z := L 0*L 1) (Finset.prod_nonneg fun _ _ ↦ (pos _).le)
    (Finset.prod_nonneg fun _ _ ↦ (pos _).le) pp
  · rw [Fin.prod_univ_five,Fin.prod_univ_five,Fin.prod_univ_eight]; dsimp; ring
  · rw [show 2*(5/8:ℝ)-1 = (4:ℝ)⁻¹ by norm_num,
      Real.le_rpow_inv_iff_of_pos (mul_nonneg (pos 0).le (pos 1).le) pp.le (by norm_num)]
    let even : Fin 4 → Fin 8 := ![0,2,4,6]
    let odd : Fin 4 → Fin 8 := ![1,3,5,7]
    calc
      (L 0*L 1)^(4:ℝ) = ∏ _ : Fin 4, (L 0*L 1) := by simp
      _ ≤ ∏ i, L (even i)*L (odd i) := Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (pos 0).le (pos 1).le) (fun i _ ↦
        mul_le_mul (order (Fin.zero_le _)) (order (by fin_cases i <;> decide)) (pos 1).le (pos _).le)
      _ = _ := by rw [Fin.prod_univ_four,Fin.prod_univ_eight]; dsimp [even,odd]; ring

/-- The actual row combination from a list of normal coefficients. -/
def flagNormalRows {K : Type} [Field K] {m n r : ℕ} (z : Fin m → Vec K n) (M : Matrix (Fin r) (Fin m) K) :
    Fin r → Vec K n := fun i ↦ ∑ j, M i j • z j

/-- Bounded coefficients in the first I(i)+1 rows give the claimed
Plücker height of the actual common kernel, uniformly in the frame. -/
theorem admissibleFlagKernel_height (K : Type) [Field K] [NumberField K] (m n r : ℕ) {E : ℝ} (hE : 1 ≤ E) :
    ∃ c ≥ (1:ℝ), ∀ (z : Fin m → Vec K n) (L : Fin m → ℝ), Monotone L →
      (∀ j, 1 ≤ L j ∧ z j ∈ integralBox K n (L j)) → ∀ (I : Fin r → Fin m) (M : Matrix (Fin r) (Fin m) K),
      (∀ i, M i ∈ integralBox K m E) → (∀ i j, I i < j → M i j = 0) → LinearIndependent K (flagNormalRows z M) →
      planeHeight (LinearMap.ker (Matrix.of (flagNormalRows z M)).mulVecLin) ≤ c * ∏ i, L (I i) := by
  classical
  obtain ⟨d,hd,kernel⟩ := commonKernel_height_le_widths K n
  let a := max 1 ((m:ℝ)^(finrank ℚ K)*E)
  have ha : 1 ≤ a := le_max_left ..
  refine ⟨d*a^r,one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ ha),?_⟩
  intro z L order box I M coeff supp ind
  have per (i k) : integralWidth ((flagNormalRows z M i) k) (a*L (I i)) := by
    let w (j : Fin m) := if j ≤ I i then z j k else 0
    have wl : 0 ≤ L (I i) := zero_le_one.trans (box _).1
    have fit (j) : integralWidth (w j) (L (I i)) := by
      dsimp only [w]; split_ifs with h
      · exact ⟨(box j).2.1 k,fun v ↦ ((box j).2.2 k v).trans (order h)⟩
      · exact ⟨isIntegral_zero,fun v ↦ by simpa [Module.finrank_pos.ne'] using wl⟩
    have value : flagNormalRows z M i k = M i ⬝ᵥ w := by
      simp only [flagNormalRows,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,dotProduct]
      apply Finset.sum_congr rfl
      intro j _
      by_cases low : j ≤ I i
      · simp [w,low]
      · simp [w,low,supp i j (lt_of_not_ge low)]
    have hh := integralDot_width (zero_le_one.trans hE) wl (coeff i)
      (show w ∈ integralBox K m (L (I i)) from ⟨fun j ↦ (fit j).1,fun j ↦ (fit j).2⟩)
    rw [value]
    exact ⟨hh.1,fun v ↦ (hh.2 v).trans (mul_le_mul_of_nonneg_right (le_max_right ..) wl)⟩
  have total := kernel r (flagNormalRows z M) (fun i ↦ a*L (I i)) ind
    (fun i ↦ ⟨fun k ↦ (per i k).1,fun k ↦ (per i k).2⟩)
  simpa only [Finset.prod_mul_distrib,Fin.prod_const,← mul_assoc] using total

end DimensionGrowth
