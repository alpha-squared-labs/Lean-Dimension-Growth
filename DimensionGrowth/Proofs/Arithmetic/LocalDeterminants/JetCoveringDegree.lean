/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.JetAuxiliaryEquation
public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.JetDegreeComparison
public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.JetCoefficientBounds

/-! Degree of the auxiliary equation on the original points. Uniformity
in the prime, coefficient height and box is inherited from `Claim.otherPrimesGain`.
The supplied local exponent may be zero, including when there is no
prescribed gain. -/

public noncomputable section
open Filter NumberField MvPolynomial
namespace DimensionGrowth

private theorem chooseJetDegree (B T M P a b c γ A η : ℝ)
    (hB : 2 ≤ B) (hT : 1 ≤ T) (hM : 1 ≤ M) (hP : 1 ≤ P) (cap : T ≤ B^A)
    (ha : a ≤ c) (hb : 0 ≤ b) (hc : 1 ≤ c) (hγ : 0 ≤ γ) (hη : 0 < η) :
    let z := T^(a/c)*M^(-b/c)*P^(-γ/c)
    ∃ t : ℕ, 4 ≤ t ∧ B^η ≤ t ∧ (t:ℝ) ≤ B^(A+η+3) ∧
      (t:ℝ) ≤ 5*B^η*max 1 z ∧
      a*Real.log T-b*Real.log M-γ*Real.log P+η*Real.log B ≤ c*Real.log t := by
  intro z
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  have cp := zero_lt_one.trans_le hc
  have zp : 0 < z := by dsimp [z]; positivity
  have logz : c*Real.log z = a*Real.log T-b*Real.log M-γ*Real.log P := by
    dsimp only [z]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (zero_lt_one.trans_le hT),Real.log_rpow (zero_lt_one.trans_le hM),
      Real.log_rpow (zero_lt_one.trans_le hP)]
    field_simp
    ring
  have zcap : z ≤ T := by
    apply (Real.log_le_log_iff zp (zero_lt_one.trans_le hT)).mp
    apply (mul_le_mul_iff_of_pos_left cp).mp
    linarith only [logz,mul_le_mul_of_nonneg_right ha (Real.log_nonneg hT),
      mul_nonneg hb (Real.log_nonneg hM),mul_nonneg hγ (Real.log_nonneg hP)]
  let W := B^η * max 1 z
  have scale := Real.one_le_rpow one hη.le
  have large : B^η ≤ W := le_mul_of_one_le_right (zero_le_one.trans scale) (le_max_left ..)
  have w1 := scale.trans large
  let t := ⌈4*W⌉₊
  have low : 4*W ≤ t := Nat.le_ceil _
  have high : (t:ℝ) ≤ 5*W := (Nat.ceil_lt_add_one (show 0 ≤ 4*W by linarith)).le.trans (by linarith)
  have wt : W ≤ t := by linarith
  have wcap : W ≤ B^η*B^A := mul_le_mul_of_nonneg_left ((max_le hT zcap).trans cap) (zero_le_one.trans scale)
  have capT : (t:ℝ) ≤ B^(A+η+3) := calc
    _ ≤ 5*(B^η*B^A) := high.trans (mul_le_mul_of_nonneg_left wcap (by norm_num))
    _ ≤ B^3*(B^η*B^A) := mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hB 3])
      (by positivity)
    _ = _ := by rw [Real.rpow_add bp,Real.rpow_add bp]; norm_num; ring
  have zlow := (mul_le_mul_of_nonneg_left (le_max_right 1 z) (zero_le_one.trans scale)).trans wt
  have lg := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos bp _) zp) zlow
  rw [Real.log_mul (by positivity) zp.ne',Real.log_rpow bp] at lg
  refine ⟨t,by exact_mod_cast (show (4:ℝ) ≤ t by linarith),large.trans wt,capT,?_,?_⟩
  · simpa only [W,mul_assoc] using high
  · linarith only [mul_le_mul_of_nonneg_left lg cp.le,logz,
      le_mul_of_one_le_left (mul_nonneg hη.le (Real.log_nonneg one)) hc]

/-- For all sufficiently large B, a gain of γ t^r − J t^(r−1) at P
gives the claimed auxiliary equation with the exact leading exponents.
The threshold depends only on the fixed parameters in front of B. -/
theorem jetCoveringDegree (bounds : Claim.otherPrimesGain) (K : Type) [Field K] [NumberField K]
    {r e : ℕ} (shape : (r=3 ∧ e=3) ∨ (r=2 ∧ 2≤e ∧ e≤4)) (A η γ J : ℝ)
    (hA : 1 ≤ A) (hη : 0 < η) (hγ : 0 ≤ γ) (hJ : 0 ≤ J) :
    ∀ᶠ B : ℝ in atTop, ∀ (g : Poly (Integers K) r) (T : ℝ) (P : Ideal (Integers K)),
      1 ≤ T → T ≤ B^A → P ≠ ⊥ → P.IsPrime → (P.absNorm:ℝ) ≤ B^A → g.totalDegree = e →
      let f := MvPolynomial.map (algebraMap (Integers K) K) g
      Irreducible (geometric f) → largeCoefficients f (B^A) →
      ∀ {ι : Type} [Finite ι] (x : ι → Vec (Integers K) r),
        (∀ i, eval (x i) g = 0 ∧ (∃ j, eval (x i) (pderiv j g) ≠ 0) ∧
          (fun j ↦ (x i j:K)) ∈ integralBox K r T) →
        (∀ t ≥ 4, ∀ rows : Fin ((t+r).choose r-(t-e+r).choose r) ↪ ι,
          monomialIdeal (x ∘ rows) t ≤ P^⌊γ*t^r-J*t^(r-1)⌋₊) →
        let a : ℝ := if r=3 then 1 else (e:ℝ)/2
        let b : ℝ := if r=3 then 1/6 else 1/2
        let c : ℝ := if r=3 then Real.sqrt 3 else (e:ℝ)^2/2
        ∃ G : Poly K r, ¬ geometric f ∣ geometric G ∧ (∀ i, eval (fun j ↦ (x i j:K)) G = 0) ∧
          (G.totalDegree:ℝ) ≤ 5*B^η*max 1 (T^(a/c)*(weightedCoefficientHeight g T)^(-b/c)*
            (P.absNorm:ℝ)^(-γ/c)) := by
  let A' := A+η+3
  have bigger : A ≤ A' := by dsimp [A']; linarith
  obtain ⟨C,hC,aux⟩ := jetAuxiliaryEquation_of_logComparison bounds K r e A' η shape (hA.trans bigger) hη
  have Jpos : 0 ≤ J+1 := by linarith
  filter_upwards [eventually_ge_atTop (2:ℝ),jetDegree_logComparison shape hC (hA.trans bigger) Jpos hη]
    with B hB compare
  intro g T P hT szT np prime szP dg f irr coeff ι _ x rows localDiv a b c
  let M := weightedCoefficientHeight g T
  have eR : 1 ≤ e ∧ e ≤ 4 ∧ 1 ≤ r := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,_,_⟩ <;> omega
  have one : 1 ≤ B := by linarith
  have ng : g ≠ 0 := by rintro rfl; simp at dg; omega
  obtain ⟨oneM,capM⟩ := weightedHeight_of_boundedCoefficients g ng hT (Real.one_le_rpow one (by linarith : 0 ≤ A)) coeff
  have oneP : (1:ℝ) ≤ P.absNorm := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp np))
  have parms : a ≤ c ∧ 0 ≤ b ∧ 1 ≤ c := by
    rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,lo,hi⟩
    · norm_num [a,b,c,Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 3)]
    · have e₂ : (2:ℝ) ≤ e := by exact_mod_cast lo
      simp only [a,b,c,show (2:ℕ) ≠ 3 by decide,ite_false]
      exact ⟨by nlinarith [sq_nonneg ((e:ℝ)-1)],by norm_num,by nlinarith [sq_nonneg ((e:ℝ)-1)]⟩
  obtain ⟨t,tmin,low,high,tcap,margin⟩ := chooseJetDegree B T M P.absNorm a b c γ A η
    hB hT oneM oneP szT parms.1 parms.2.1 parms.2.2 hγ hη
  let v := ⌊γ*(t:ℝ)^r-J*(t:ℝ)^(r-1)⌋₊
  have tp : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have actual : γ*(t:ℝ)^r-(J+1)*(t:ℝ)^(r-1) ≤ v := by
    linarith only [Nat.lt_floor_add_one (γ*(t:ℝ)^r-J*(t:ℝ)^(r-1)),one_le_pow₀ (n := r-1) tp]
  have cap := Real.rpow_le_rpow_of_exponent_le one bigger
  have coeff' : largeCoefficients f (B^A') := fun i mem ↦
    ⟨(coeff i mem).1,fun place ↦ ((coeff i mem).2 place).trans cap⟩
  have enough := compare t v T M P.absNorm γ (eR.2.1.trans tmin) low
    hT (szT.trans cap) oneM (capM.trans cap) oneP (szP.trans cap) actual margin
  obtain ⟨G,deg,proper,on⟩ := aux g B T t v P hB hT (szT.trans cap) low high (eR.2.1.trans tmin)
    dg np prime irr coeff' enough x rows (localDiv t tmin)
  exact ⟨G,proper,on,(Nat.cast_le.mpr deg).trans tcap⟩

end DimensionGrowth
