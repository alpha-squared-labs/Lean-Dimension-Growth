/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricParameters
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.BinaryNorm

/-! Counting the nonexceptional plane fibres before summing over parameters. -/

public noncomputable section
open NumberField MvPolynomial
open scoped BigOperators

namespace DimensionGrowth

/-- Use the binary norm theorem directly on integral elements of K. -/
theorem binaryNormHouse_bound (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
      ∀ T : ℝ, 2 ≤ T → ∀ d m : K, d ≠ 0 → m ≠ 0 → HouseBound d T → IsIntegral ℤ m →
        CardBound {p : K × K | p.1^2-d*p.2^2 = m ∧ HouseBound p.1 T ∧ HouseBound p.2 T} (C*T^ε) := by
  obtain ⟨C,hC,bound⟩ := binaryNormSolutions_bound D hε
  refine ⟨C,hC,?_⟩
  intro K _ _ hK T hT d m hd hm hd' hm'
  let d' : 𝓞 K := ⟨d,hd'.1⟩
  let m' : 𝓞 K := ⟨m,hm'⟩
  have cb := bound K hK d' m' (RingOfIntegers.coe_ne_zero_iff.mp hd)
    (RingOfIntegers.coe_ne_zero_iff.mp hm) T hT hd'.2
  let f (p : 𝓞 K × 𝓞 K) : K × K := (p.1,p.2)
  let S := {p : 𝓞 K × 𝓞 K | p.1^2-d'*p.2^2=m' ∧
    ∀ v : InfinitePlace K, v (p.1 : K) ≤ T ∧ v (p.2 : K) ≤ T}
  have sub : {p : K × K | p.1^2-d*p.2^2=m ∧ HouseBound p.1 T ∧ HouseBound p.2 T} ⊆ f '' S := by
    rintro ⟨x,y⟩ ⟨eq,hx,hy⟩
    exact ⟨(⟨x,hx.1⟩,⟨y,hy.1⟩),⟨Subtype.ext eq,fun v ↦ ⟨hx.2 v,hy.2 v⟩⟩,rfl⟩
  exact ⟨(cb.1.image f).subset sub, (Nat.cast_le.mpr ((Set.ncard_le_ncard sub (cb.1.image f)).trans
    (Set.ncard_image_le cb.1))).trans cb.2⟩

/-- Sum only the fibres with nonzero right hand side in the norm equation.
The constant is chosen before the quadratic equation, its plane, its points,
and both bounds B and T. -/
theorem quadricRegularBox (K : Type) [Field K] [NumberField K] (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Poly K n} (P : QuadricFrame F) {i j}, P.pivotDet i j ≠ 0 →
      ∀ B ≥ (1:ℝ), ∀ T ≥ (2:ℝ), ∀ Z : Finset (Vec K n),
        (∀ p ∈ Z, p ∈ zeroBox F B ∧ eval p P.exceptionalEquation ≠ 0 ∧
          HouseBound (P.normX p) T ∧ HouseBound (P.normY p) T) →
        HouseBound P.disc T → (Z.card : ℝ) ≤ C * B^(n-2) * T^η := by
  classical
  let r := Module.finrank ℚ K
  obtain ⟨C,hC,norms⟩ := binaryNormHouse_bound r hη
  let A : ℝ := (3^r*24^r)^n
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A*C,mul_pos hA hC,?_⟩
  intro F P i j det B hB T hT Z hz hd
  let params := Z.image (P.planeParameter i j)
  have keyBound := P.planeParameter_card det hB Z (fun p hp ↦ (hz p hp).1.1)
  let coord (p : Vec K n) := (P.normX p, P.normY p)
  have fiber (t) (ht : t ∈ params) :
      ((Z.filter (fun p ↦ P.planeParameter i j p = t)).card : ℝ) ≤ C*T^η := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨qz, qn, qx, qy⟩ := hz q hq
    let m := eval q P.exceptionalEquation
    have intm : IsIntegral ℤ m := by
      rw [show m = _ from P.exceptional_eval q]
      exact (qx.1.pow 2).sub (hd.1.mul (qy.1.pow 2))
    have cb := norms K le_rfl T hT P.disc m P.discriminant_nonzero qn hd intm
    refine (Nat.cast_le.mpr (Finset.card_le_card_of_injOn (t := cb.1.toFinset) coord ?_ ?_)).trans ?_
    · intro p hp
      obtain ⟨hp,eq⟩ := Finset.mem_filter.mp hp
      obtain ⟨pz,_,px,py⟩ := hz p hp
      obtain ⟨x,y,shift⟩ := P.shift_of_parameter_eq det eq
      have level := P.norm_shift q x y
      dsimp only at level
      rw [← shift,pz.2,qz.2,mul_zero,add_zero,add_zero] at level
      exact cb.1.mem_toFinset.mpr ⟨level.trans (P.exceptional_eval q).symm,px,py⟩
    · intro p hp p' hp' eq
      obtain ⟨x,y,shift⟩ := P.shift_of_parameter_eq det
        ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm)
      exact P.norm_coordinates_injective shift (congrArg Prod.fst eq) (congrArg Prod.snd eq)
    · simpa only [← Set.ncard_eq_toFinset_card _ cb.1] using cb.2
  calc
    (Z.card : ℝ) = ∑ t ∈ params, ((Z.filter (fun p ↦ P.planeParameter i j p = t)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_image (P.planeParameter i j) Z
    _ ≤ ∑ _ ∈ params, C*T^η := Finset.sum_le_sum fiber
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ (A*B^(n-2))*(C*T^η) := mul_le_mul_of_nonneg_right keyBound (by positivity)
        _ = _ := by ring

/-- A single positive exponent bounds the house of the two norm coordinates
and of the discriminant after polynomial coefficient reconstruction. -/
theorem quadricNorm_exponent (n t : ℕ) (H : ℝ) (hH : 1 ≤ H) :
    ∃ e : ℕ, 0 < e ∧ ∀ (K : Type) [Field K] [NumberField K] {F : Poly K n} (P : QuadricFrame F),
      F.IsHomogeneous 2 → ∀ B ≥ (2:ℝ), largeCoefficients F (H*B^t) →
      ∀ p ∈ integralBox K n B, HouseBound P.disc (B^e) ∧
        HouseBound (P.normX p) (B^e) ∧ HouseBound (P.normY p) (B^e) := by
  let M := max 1 ((n+1).choose 2 : ℝ)
  let c := 15*(4*M*H)^2
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt c (by norm_num : (1:ℝ) < 2)
  refine ⟨k+(t+2)*2, by omega, ?_⟩
  intro K _ _ F P hom B hB coeffs p hp
  have hB₁ : 1 ≤ B := by linarith
  have hB₀ : 0 ≤ B := by linarith
  have h := quadricNorm_house P hom hB (one_le_mul_of_one_le_of_one_le hH (one_le_pow₀ hB₁)) coeffs
    (fun i ↦ HouseBound.of_width ⟨hp.1 i, hp.2 i⟩ hB₁)
  have bound : 15*(M*(H*B^t)*(2*B)^2)^2 ≤ B^(k+(t+2)*2) := by
    rw [pow_add, pow_mul, pow_add]
    calc
      _ = c*(B^t*B^2)^2 := by dsimp [c]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hk.le.trans (pow_le_pow_left₀ (by norm_num) hB _)) (sq_nonneg _)
  exact ⟨h.1.mono bound,h.2.1.mono bound,h.2.2.mono bound⟩

end DimensionGrowth
