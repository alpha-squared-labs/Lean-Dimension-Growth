/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightBinaryReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankOneBinaryFlagHeight

/-! The rank-one height bound for the six parameter rows of the count for codimension-two spans of
maximal singular components uses the given quotient map at the unit box. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

def eightWeightParameterRows {k : Type} [Field k] {n : ℕ}
    (L : Vec k n →ₗ[k] Vec k 8) (σ : Equiv.Perm (Fin 8)) : Fin 6 → Vec k n :=
  fun i ↦ L.toMatrix'.row (σ (i.castAdd 2))

/-- On the given number-field quotient frame, the rank-one flag's
linear direction and the original kernel together have height O(B²).
The normal can depend on the cubic and the frame. -/
theorem eightWeight_squareFlagHeight_of_parameterBudget (K : Type) [Field K] [NumberField K] (n : ℕ)
    {A : ℝ} (hA : 1 ≤ A) : ∃ D ≥ (1:ℝ), ∀ (F : Poly K n)
      (w : Vec ℝ 8) (L : Vec K n →ₗ[K] Vec K 8) (B : ℝ) (U Y : Submodule K (Vec K n)),
      geoForm 3 F → Function.Surjective L → (1+2*(∑ i : Fin 6,w (Tuple.sort w (i.castAdd 2)))-w (Tuple.sort w 0)≤100/19) →
      L '' integralBox K n 1 ⊆ rectBox (fun i ↦ A*(A*coeffHeight F)^(w i)) →
      normalFlag F U (LinearMap.ker (Matrix.of (eightWeightParameterRows L (Tuple.sort w))).mulVecLin) Y 1 →
      1 ≤ B → coeffHeight F ≤ B^(19/25:ℝ) → planeHeight U ≤ D*B^2 := by
  classical
  obtain ⟨C,hC,height⟩ := rankOneBinaryFlag_kernelHeight K n
  let D := C*A^12*A^(100/19:ℝ)
  have hd : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hA)) (Real.one_le_rpow hA (by norm_num))
  refine ⟨D,hd,?_⟩
  intro F w L B U Y geo sur budget image flag hB low
  let σ := Tuple.sort w
  let u := w ∘ σ
  let P := ∑ i : Fin 6, u (i.castAdd 2)
  let H := A*coeffHeight F
  let R (i : Fin 6) := A*H^(u (i.castAdd 2))
  let z := eightWeightParameterRows L σ
  have aa := zero_lt_one.trans_le hA
  have hu : 1 ≤ H := one_le_mul_of_one_le_of_one_le hA (Height.one_le_mulHeight _)
  have hp := zero_lt_one.trans_le hu
  have bp := zero_lt_one.trans_le hB
  have surM : Function.Surjective L.toMatrix'.mulVec := by
    intro y
    obtain ⟨x,hx⟩ := sur y
    exact ⟨x,(L.toMatrix'_mulVec x).trans hx⟩
  have rows : LinearIndependent K L.toMatrix'.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,Matrix.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp surM])
  have ind : LinearIndependent K z := rows.comp _ (σ.injective.comp (Fin.castAdd_injective 6 2))
  have small (i) : z i ∈ integralBox K n (R i) := by
    have side (j : Fin n) : integralWidth (z i j) (R i) := by
      have point : Pi.single j (1:K) ∈ integralBox K n 1 := by
        constructor
        · intro t; by_cases eq : t = j <;> simp [eq,Pi.single_eq_of_ne,isIntegral_zero,isIntegral_one]
        · intro t v; by_cases eq : t = j <;> simp [eq,Pi.single_eq_of_ne,zero_pow finrank_pos.ne']
      exact image ⟨_,point,rfl⟩ (σ (i.castAdd 2))
    exact ⟨fun j ↦ (side j).1,fun j ↦ (side j).2⟩
  have floor (i : Fin 6) : H^(u 0) ≤ R i := (Real.rpow_le_rpow_of_exponent_le hu
    (Tuple.monotone_sort w (Fin.zero_le (i.castAdd 2)))).trans
    (le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) hA)
  change 1+2*P-u 0≤100/19 at budget
  have volume : (∏ i,R i) = A^6*H^P := by
    simp only [R,P,Finset.prod_mul_distrib,Fin.prod_const,Real.rpow_sum_of_pos hp]
  have raw := height F 5 z R (H^(u 0)) U Y geo ind small (Real.rpow_nonneg hp.le _) floor flag
  rw [volume] at raw
  have widen : coeffHeight F ≤ H := le_mul_of_one_le_left (Height.mulHeight_pos _).le hA
  have bound : planeHeight U^2 ≤ (C*A^12)*H^(1+2*P-u 0) := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hp (u 0))).mpr at raw
    refine raw.trans ?_
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hp (u 0))).mpr
    calc
      _ ≤ C*H*(A^6*H^P)^2 := by gcongr
      _ = (C*A^12)*H^(1+2*P) := by
        rw [Real.rpow_add hp,Real.rpow_one,show 2*P = P+P by ring,Real.rpow_add hp]; ring
      _ = _ := by rw [mul_assoc (C*A^12),← Real.rpow_add hp,sub_add_cancel]
  have powered : H^(100/19:ℝ) ≤ A^(100/19:ℝ)*B^4 := by
    rw [show H = A*coeffHeight F from rfl,
      Real.mul_rpow aa.le (show 0 ≤ coeffHeight F from (Height.mulHeight_pos _).le)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg aa.le _)
    calc
      _ ≤ (B^(19/25:ℝ))^(100/19:ℝ) := Real.rpow_le_rpow (Height.mulHeight_pos _).le low (by norm_num)
      _ = B^((19/25:ℝ)*(100/19)) := (Real.rpow_mul bp.le ..).symm
      _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hB (by norm_num : (19/25:ℝ)*(100/19) ≤ 4)).trans_eq (Real.rpow_ofNat ..)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg (zero_le_one.trans hd) (sq_nonneg _))
  calc
    _ ≤ (C*A^12)*H^(1+2*P-u 0) := bound
    _ ≤ (C*A^12)*(A^(100/19:ℝ)*B^4) := mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hu budget).trans powered) (by positivity)
    _ = D*B^4 := by dsimp [D]; ring
    _ ≤ (D*B^2)^2 := by
      rw [mul_pow,← pow_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hd (by decide : 1 ≤ 2)) (by positivity)

theorem eightWeightBinaryBlock.squareBudget {K : Type} [Field K] {G : Poly K 8} {w : Vec ℝ 8}
    (block : eightWeightBinaryBlock G w) : 1+2*(∑ i : Fin 6,w (Tuple.sort w (i.castAdd 2)))-w (Tuple.sort w 0)≤100/19 := by
  let σ := Tuple.sort w
  have total : (∑ i,w i)=(∑ i : Fin 6,w (σ (i.castAdd 2)))+(w (σ 6)+w (σ 7)) := by
    rw [←Equiv.sum_comp σ w,Fin.sum_univ_add (a:=6) (b:=2),Fin.sum_univ_two]; rfl
  have bound := block.2.2.2.2.2.2.2.2.2
  change (∑ i,w i)+1/2-w (σ 7)-w (σ 6)-w (σ 0)/2≤47/18 at bound
  change 1+2*(∑ i : Fin 6,w (σ (i.castAdd 2)))-w (σ 0)≤100/19
  linarith only [bound,total]

theorem eightWeight_squareFlagHeight (K : Type) [Field K] [NumberField K] (n : ℕ)
    {A : ℝ} (hA : 1 ≤ A) : ∃ D ≥ (1:ℝ), ∀ (F : Poly K n) (G : Poly K 8)
      (w : Vec ℝ 8) (L : Vec K n →ₗ[K] Vec K 8) (B : ℝ) (U Y : Submodule K (Vec K n)),
      geoForm 3 F → Function.Surjective L → eightWeightBinaryBlock G w →
      L '' integralBox K n 1 ⊆ rectBox (fun i ↦ A*(A*coeffHeight F)^(w i)) →
      normalFlag F U (LinearMap.ker (Matrix.of (eightWeightParameterRows L (Tuple.sort w))).mulVecLin) Y 1 →
      1 ≤ B → coeffHeight F ≤ B^(19/25:ℝ) → planeHeight U ≤ D*B^2 := by
  obtain ⟨D,hd,height⟩ := eightWeight_squareFlagHeight_of_parameterBudget K n hA
  exact ⟨D,hd,fun F _ w L B U Y geo sur block ↦ height F w L B U Y geo sur block.squareBudget⟩

end DimensionGrowth
