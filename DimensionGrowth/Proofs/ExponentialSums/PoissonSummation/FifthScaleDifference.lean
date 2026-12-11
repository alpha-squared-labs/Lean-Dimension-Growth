/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.IdealShifts
public import DimensionGrowth.Statements.Polars

/-! At the fifth scale the actual difference set lies in the width-B pool of the quadric-span
count in effective rank at least ten. The physical cutoff may occupy any fixed dilation. -/

public noncomputable section
open NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem scaledDifference_inShiftPool (θ s : ℝ) (short : 0≤θ) (balance : s+θ=1) (K : Type) [Field K] [NumberField K] (n : ℕ)
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) (M : ℝ) (one : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (P : Ideal (𝓞 K)) (_small : P ∈ primeDyad K (B^s)),
      let L := B^θ
      ∃ D : Finset (Vec (𝓞 K) n), 0 ∈ D ∧ (D : Set _) ⊆ shiftPool n P B ∧
        ∀ (F : Poly (𝓞 K) n) (f : Vec (𝓞 K) n →₀ ℝ), map (Ideal.Quotient.mk P) F ≠ 0 →
          (map (Ideal.Quotient.mk P) F).totalDegree ≤ 3 →
          (∀ x ∈ f.support, ∀ i, integralWidth (x i:K) (M*B)) →
          let A := {x : Vec (𝓞 K) n | eval x F ∈ P}
          let E := ∑ x ∈ f.support, A.indicator (fun z ↦ f z) x
          |E|^2 ≤ C*B^((n:ℝ)-s)*((∑ h ∈ D, |∑ x ∈ f.support, f (x+h)*f x|)/L^n) := by
  obtain ⟨c,hc,choose⟩ := arithmeticTwoPrimeDifference_withRadius K n b M one
  obtain ⟨C,hC,count⟩ := choose c hc
  refine ⟨C,hc.trans hC,c,?_⟩
  intro B high P small L
  let : P.IsMaximal := small.2.1.isMaximal small.1
  have bo := hc.trans high
  have bp := zero_lt_one.trans_le bo
  have lp : 0 < L := Real.rpow_pos_of_pos bp _
  have scale : (P.absNorm:ℝ)*L ≤ 2*B := calc
    _ ≤ (2*B^s)*L := mul_le_mul_of_nonneg_right small.2.2.2 lp.le
    _ = 2*B := by dsimp only [L]; rw [mul_assoc,←Real.rpow_add bp,balance,Real.rpow_one]
  obtain ⟨H,h0,_,width,difference⟩ := count P small.1 B L high (Real.one_le_rpow bo short) scale
  let D := H.biUnion (fun u ↦ H.image (fun v ↦ u-v))
  have cp := zero_lt_one.trans_le hc
  refine ⟨D,Finset.mem_biUnion.mpr ⟨0,h0,Finset.mem_image.mpr ⟨0,h0,sub_self _⟩⟩,?_,?_⟩
  · intro h hh
    have wh i := (width h hh i).2
    rw [show c*(B/c)=B by field_simp] at wh
    exact ⟨fun i ↦ (width h hh i).1,fun i ↦ (wh i).1,fun i ↦ (wh i).2⟩
  · intro F f nonzero degree support A E
    let S := ∑ h ∈ D, |∑ x ∈ f.support, f (x+h)*f x|
    have nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have coeff : C*B^n/(P.absNorm:ℝ) ≤ C*B^((n:ℝ)-s) := calc
      _ ≤ C*B^n/B^s := div_le_div_of_nonneg_left (mul_nonneg (zero_le_one.trans (hc.trans hC))
        (pow_nonneg bp.le _)) (Real.rpow_pos_of_pos bp _) small.2.2.1
      _ = _ := by rw [Real.rpow_sub bp,Real.rpow_natCast,mul_div_assoc]
    have bound := difference F f nonzero degree support
    change |E|^2 ≤ C*B^n/((P.absNorm:ℝ)*L^n)*S at bound
    exact bound.trans ((by ring : C*B^n/((P.absNorm:ℝ)*L^n)*S = (C*B^n/(P.absNorm:ℝ))*(S/L^n)) ▸
      mul_le_mul_of_nonneg_right coeff (div_nonneg nonneg (pow_nonneg lp.le _)))

theorem fifthScaleDifference_inShiftPool (K : Type) [Field K] [NumberField K] (n : ℕ)
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) (M : ℝ) (one : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (P : Ideal (𝓞 K)) (_small : P ∈ primeDyad K (B^(4/5:ℝ))),
      let L := B^(1/5:ℝ)
      ∃ D : Finset (Vec (𝓞 K) n), 0 ∈ D ∧ (D : Set _) ⊆ shiftPool n P B ∧
        ∀ (F : Poly (𝓞 K) n) (f : Vec (𝓞 K) n →₀ ℝ), map (Ideal.Quotient.mk P) F ≠ 0 →
          (map (Ideal.Quotient.mk P) F).totalDegree ≤ 3 →
          (∀ x ∈ f.support, ∀ i, integralWidth (x i:K) (M*B)) →
          let A := {x : Vec (𝓞 K) n | eval x F ∈ P}
          let E := ∑ x ∈ f.support, A.indicator (fun z ↦ f z) x
          |E|^2 ≤ C*B^((n:ℝ)-4/5)*((∑ h ∈ D, |∑ x ∈ f.support, f (x+h)*f x|)/L^n) :=
  scaledDifference_inShiftPool (1/5) (4/5) (by norm_num) (by norm_num) K n b M one

/-- A loss of two epsilon in the mean absolute correlation gives one
epsilon in the signed original count, with uniform constants. -/
theorem fifthScaleDifference_count {n : ℕ} {C A E T B η : ℝ} (bp : 0 < B) (cp : 0 ≤ C) (ap : 0 ≤ A)
    (difference : |E|^2 ≤ C*B^((n:ℝ)-4/5)*T)
    (average : T ≤ A*B^((n:ℝ)-16/5+2*η)) :
    |E| ≤ Real.sqrt (C*A)*B^((n:ℝ)-2+η) := by
  have bound := difference.trans (mul_le_mul_of_nonneg_left average (mul_nonneg cp (Real.rpow_nonneg bp.le _)))
  have eq : (Real.sqrt (C*A)*B^((n:ℝ)-2+η))^2 =
      C*B^((n:ℝ)-4/5)*(A*B^((n:ℝ)-16/5+2*η)) := by
    rw [mul_pow,Real.sq_sqrt (mul_nonneg cp ap),←Real.rpow_mul_natCast bp.le]
    have ex : ((n:ℝ)-2+η)*(2:ℕ) = ((n:ℝ)-4/5)+((n:ℝ)-16/5+2*η) := by push_cast; ring
    rw [ex,Real.rpow_add bp]
    ring
  exact le_of_sq_le_sq (bound.trans_eq eq.symm) (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg bp.le _))

end DimensionGrowth
