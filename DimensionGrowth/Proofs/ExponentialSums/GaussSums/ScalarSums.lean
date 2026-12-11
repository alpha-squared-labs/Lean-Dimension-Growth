/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums

/-! The scalar sums in GAUSS. The quadratic twist is evaluated by Fourier
orthogonality and completion of a square over the given finite field. -/

public noncomputable section
open scoped BigOperators

namespace DimensionGrowth

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

private def χ (r : k) : ℂ := quadraticChar k r

private def gauss (ψ : AddChar k ℂ) (c : k) : ℂ := ∑ x : k, ψ (c*x^2)

private theorem sum_char_mul (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (c : k) :
    ∑ x : k, ψ (c*x) = if c = 0 then (Fintype.card k : ℂ) else 0 := by
  simpa only [mul_comm c, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift c (AddChar.IsPrimitive.of_ne_one hψ)

private theorem gauss_as_twist (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (hchar : ringChar k ≠ 2)
    (c : k) (hc : c ≠ 0) : gauss ψ c = ∑ y : k, χ y * ψ (c*y) := by
  classical
  have hfiber (y : k) : ((Finset.univ.filter (fun x : k ↦ x^2 = y)).card : ℂ) = χ y + 1 := by
    have h : ((Finset.univ.filter (fun x : k ↦ x^2 = y)).card : ℤ) = quadraticChar k y + 1 := by
      simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts hchar y
    unfold χ
    exact_mod_cast h
  rw [gauss, ← Finset.sum_fiberwise' Finset.univ (fun x : k ↦ x^2) (fun y ↦ ψ (c*y))]
  simp only [Finset.sum_const, nsmul_eq_mul, hfiber, add_mul, one_mul, Finset.sum_add_distrib,
    sum_char_mul ψ hψ, hc, ite_false, add_zero]

private theorem gauss_scale (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (hchar : ringChar k ≠ 2)
    {c r : k} (hc : c ≠ 0) (hr : r ≠ 0) : gauss ψ (c*r) = χ r * gauss ψ c := by
  rw [gauss_as_twist ψ hψ hchar _ (mul_ne_zero hc hr), gauss_as_twist ψ hψ hchar _ hc,
    ← Equiv.sum_comp (Equiv.mulLeft₀ r hr) (fun y : k ↦ χ y * ψ (c*y)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hr₂ : χ r ^ 2 = 1 := by unfold χ; exact_mod_cast quadraticChar_sq_one hr
  change χ x * ψ (c*r*x) = χ r * (χ (r*x) * ψ (c*(r*x)))
  have hm : χ (r*x) = χ r * χ x := by simp only [χ, map_mul, Int.cast_mul]
  rw [hm, ← mul_assoc c r x]
  linear_combination -(χ x * ψ (c*r*x)) * hr₂

omit [DecidableEq k] in
private theorem gauss_norm (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (hchar : ringChar k ≠ 2)
    {c : k} (hc : c ≠ 0) : ‖gauss ψ c‖ = Real.sqrt (residueSize k) := by
  let M : Mat k 1 := Matrix.diagonal (fun _ ↦ c)
  have hM : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr <| by simp [M, hc]
  have h := (quadratic_rank_radical ψ hψ hchar M (Matrix.isSymm_diagonal _) 0).1
    (fun _ _ ↦ by simp [dot])
  have hs : phaseSum ψ Set.univ (fun x : Vec k 1 ↦ quad M x + dot 0 x) = gauss ψ c := by
    simp only [phaseSum, Set.mem_univ, ite_true, gauss]
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) k) (fun x : k ↦ ψ (c*x^2))]
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    change quad M x + dot 0 x = c*(x 0)^2
    simp [quad, dot, M]
    ring
  rw [hs, M.rank_of_isUnit hM] at h
  rw [Real.sqrt_eq_rpow]
  norm_num at h ⊢
  exact h

/-- A common nonzero Fourier multiplier leaves the product of two
quadratic Gauss sums unchanged. The unscaled product has norm q. -/
theorem binaryGaussProduct (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (hchar : ringChar k ≠ 2)
    {m n : k} (hm : m ≠ 0) (hn : n ≠ 0) :
    let G := fun c : k ↦ ∑ x : k, ψ (c*x^2)
    (∀ t : k, t ≠ 0 → G (t*m) * G (t*n) = G m * G n) ∧
      ‖G m * G n‖ = residueSize k := by
  change (∀ t : k, t ≠ 0 → gauss ψ (t*m) * gauss ψ (t*n) = gauss ψ m * gauss ψ n) ∧
    ‖gauss ψ m * gauss ψ n‖ = _
  constructor
  · intro t ht
    rw [mul_comm t m, mul_comm t n, gauss_scale ψ hψ hchar hm ht, gauss_scale ψ hψ hchar hn ht]
    have hs : χ t ^ 2 = 1 := by unfold χ; exact_mod_cast quadraticChar_sq_one ht
    linear_combination gauss ψ m * gauss ψ n * hs
  · rw [norm_mul, gauss_norm ψ hψ hchar hm, gauss_norm ψ hψ hchar hn,
      Real.mul_self_sqrt (by unfold residueSize; positivity)]

/-- The untwisted scalar sum is the classical two-parameter Kloosterman sum. -/
@[expose] def kloostermanSum (ψ : AddChar k ℂ) (a d : k) : ℂ :=
  ∑ r : k, if r = 0 then 0 else ψ (a*r+d/r)

/-- The multiplicative character vanishes at zero, including when a phase
coefficient is zero. -/
def salieSum (ψ : AddChar k ℂ) (a d : k) : ℂ :=
  ∑ r : k, (quadraticChar k r : ℂ) * ψ (a*r+d/r)

private theorem salie_frequency (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (hchar : ringChar k ≠ 2)
    {d : k} (hd : d ≠ 0) (r : k) :
    ∑ x : k, ψ (2*d*x-r*d*x^2) = ψ (d/r) * (χ r * gauss ψ (-d)) := by
  by_cases hr : r = 0
  · subst r
    simp [χ, sum_char_mul ψ hψ, Ring.two_ne_zero hchar, hd]
  · calc
      _ = ψ (d/r) * ∑ x : k, ψ (((-d)*r)*(x-r⁻¹)^2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [← AddChar.map_add_eq_mul]
        congr 1
        field_simp [hr]
        ring
      _ = ψ (d/r) * gauss ψ ((-d)*r) := by
        congr 1
        exact Equiv.sum_comp (Equiv.subRight r⁻¹) (fun x ↦ ψ (((-d)*r)*x^2))
      _ = _ := by rw [gauss_scale ψ hψ hchar (neg_ne_zero.mpr hd) hr]

/-- Fourier inversion converts the twisted reciprocal sum into a sum over
the (at most two) roots of d x² = a. The multiplier has absolute value √q. -/
private theorem salie_identity (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (hchar : ringChar k ≠ 2)
    (a : k) {d : k} (hd : d ≠ 0) :
    gauss ψ (-d) * salieSum ψ a d =
      (Fintype.card k : ℂ) * ∑ x : k with a = d*x^2, ψ (2*d*x) := by
  calc
    _ = ∑ r : k, ψ (a*r) * ∑ x : k, ψ (2*d*x-r*d*x^2) := by
      simp_rw [salie_frequency ψ hψ hchar hd]
      rw [salieSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [AddChar.map_add_eq_mul]
      dsimp only [χ]
      ring
    _ = ∑ x : k, ψ (2*d*x) * ∑ r : k, ψ ((a-d*x^2)*r) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro r _
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    _ = _ := by
      simp_rw [sum_char_mul ψ hψ, sub_eq_zero]
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp [mul_comm]

/-- The Salié bound includes the cases where one or both phase coefficients vanish. -/
theorem salieSum_bound (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (hchar : ringChar k ≠ 2) (a d : k) :
    ‖salieSum ψ a d‖ ≤ 2*Real.sqrt (residueSize k) := by
  have hq : 0 < residueSize k := by unfold residueSize; positivity
  by_cases hd : d = 0
  · subst d
    by_cases ha : a = 0
    · subst a
      have hz : (∑ r : k, (quadraticChar k r : ℂ)) = 0 := by
        exact_mod_cast quadraticChar_sum_zero hchar
      simp only [salieSum, zero_mul, zero_div, add_zero, AddChar.map_zero_eq_one, mul_one,
        hz, norm_zero]
      positivity
    · have h : salieSum ψ a 0 = gauss ψ a := by
        rw [gauss_as_twist ψ hψ hchar _ ha]
        simp [salieSum, χ]
      rw [h, gauss_norm ψ hψ hchar ha]
      linarith [Real.sqrt_nonneg (residueSize k)]
  let roots := Finset.univ.filter fun x : k ↦ a = d*x^2
  have hroots : roots = Finset.univ.filter (fun x : k ↦ x^2 = a/d) := by
    ext x
    simp [roots, eq_div_iff hd, mul_comm d, eq_comm]
  have hcard : roots.card ≤ 2 := by
    have hc : (roots.card : ℤ) = quadraticChar k (a/d) + 1 := by
      rw [hroots]
      simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts hchar (a/d)
    have hχ := quadraticChar_isQuadratic k (a/d)
    have h : (roots.card : ℤ) ≤ 2 := by rcases hχ with h | h | h <;> omega
    exact_mod_cast h
  have hb : ‖∑ x ∈ roots, ψ (2*d*x)‖ ≤ 2 := calc
    _ ≤ ∑ x ∈ roots, ‖ψ (2*d*x)‖ := norm_sum_le ..
    _ = (roots.card : ℝ) := by simp
    _ ≤ 2 := by exact_mod_cast hcard
  have he := congrArg norm (salie_identity ψ hψ hchar a hd)
  simp only [norm_mul, gauss_norm ψ hψ hchar (neg_ne_zero.mpr hd), Complex.norm_natCast] at he
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hq)
  calc
    _ = residueSize k * ‖∑ x ∈ roots, ψ (2*d*x)‖ := he
    _ ≤ residueSize k*2 := mul_le_mul_of_nonneg_left hb hq.le
    _ = Real.sqrt (residueSize k)*(2*Real.sqrt (residueSize k)) := by
      nlinarith [Real.sq_sqrt hq.le]

private theorem kloosterman_swap (ψ : AddChar k ℂ) (a d : k) :
    kloostermanSum ψ a d = kloostermanSum ψ d a := by
  unfold kloostermanSum
  conv_rhs => rw [← Equiv.sum_comp (Equiv.inv k)]
  apply Finset.sum_congr rfl
  intro r _
  change _ = if r⁻¹ = 0 then 0 else ψ (d*r⁻¹+a/r⁻¹)
  simp [div_eq_mul_inv, add_comm]

private theorem kloosterman_scale (ψ : AddChar k ℂ) (a d : k) (ha : a ≠ 0) :
    kloostermanSum ψ a d = kloostermanSum ψ 1 (a*d) := by
  unfold kloostermanSum
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft₀ a ha)]
  apply Finset.sum_congr rfl
  intro r _
  change _ = if a*r = 0 then 0 else ψ (1*(a*r)+(a*d)/(a*r))
  simp [ha, mul_div_mul_left]

private theorem kloosterman_zero (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (a : k) :
    kloostermanSum ψ a 0 = (if a = 0 then (Fintype.card k : ℂ) else 0) - 1 := by
  unfold kloostermanSum
  have ht (r : k) : (if r = 0 then (0:ℂ) else ψ (a*r+0/r)) =
      ψ (a*r) - (if r = 0 then 1 else 0) := by
    split_ifs with h <;> simp [*]
  simp_rw [ht]
  rw [Finset.sum_sub_distrib, sum_char_mul ψ hψ]
  simp

/-- The only input in the scalar part of GAUSS is the Weil bound for the
untwisted Kloosterman family at nonzero parameter, normalized to a = 1. -/
theorem scalarSums_of_kloosterman (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (hchar : ringChar k ≠ 2)
    (hK : ∀ z : k, z ≠ 0 → ‖kloostermanSum ψ 1 z‖ ≤ 2*Real.sqrt (residueSize k)) :
    ∀ (a d : k) (R : ℕ), let S := ∑ r : k, if r = 0 then (0:ℂ) else
        (quadraticChar k r : ℂ)^R * ψ (a*r+d/r)
      (a ≠ 0 ∨ d ≠ 0 ∨ Odd R → ‖S‖ ≤ 2*Real.sqrt (residueSize k)) ∧
        (a = 0 → d = 0 → Even R → S = Fintype.card k - 1) := by
  intro a d R
  let S := ∑ r : k, if r = 0 then (0:ℂ) else (quadraticChar k r : ℂ)^R * ψ (a*r+d/r)
  change (_ → ‖S‖ ≤ _) ∧ (_ → _ → _ → S = _)
  have hsquare (r : k) (hr : r ≠ 0) : ((quadraticChar k r : ℂ)^2) = 1 := by
    exact_mod_cast quadraticChar_sq_one hr
  rcases Nat.even_or_odd R with hR | hR
  · obtain ⟨j, hj⟩ := hR
    have he : S = kloostermanSum ψ a d := by
      apply Finset.sum_congr rfl
      intro r _
      split_ifs with h
      · rfl
      · rw [hj, ← two_mul, pow_mul, hsquare r h, one_pow, one_mul]
    rw [he]
    constructor
    · intro h
      have hq : (1:ℝ) ≤ residueSize k := by
        dsimp [residueSize]
        exact_mod_cast Fintype.card_pos (α := k)
      have hb : ‖(-1:ℂ)‖ ≤ 2*Real.sqrt (residueSize k) := by
        have := Real.sqrt_le_sqrt hq
        simp only [Real.sqrt_one] at this
        simpa using (by linarith : (1:ℝ) ≤ 2*Real.sqrt (residueSize k))
      by_cases ha : a = 0
      · have hd : d ≠ 0 := by
          rcases h with h | h | ⟨i, hi⟩
          · exact (h ha).elim
          · exact h
          · omega
        rw [ha, kloosterman_swap, kloosterman_zero ψ hψ, ite_eq_right hd, zero_sub]
        exact hb
      · by_cases hd : d = 0
        · rw [hd, kloosterman_zero ψ hψ, ite_eq_right ha, zero_sub]
          exact hb
        · rw [kloosterman_scale ψ a d ha]
          exact hK _ (mul_ne_zero ha hd)
    · rintro rfl rfl _
      simp [kloosterman_zero ψ hψ]
  · obtain ⟨j, hj⟩ := hR
    have ho : S = salieSum ψ a d := by
      apply Finset.sum_congr rfl
      intro r _
      split_ifs with hr
      · simp [hr]
      · rw [hj, pow_succ, pow_mul, hsquare r hr, one_pow, one_mul]
    refine ⟨fun _ ↦ ho ▸ salieSum_bound ψ hψ hchar a d, ?_⟩
    rintro _ _ ⟨j', hj'⟩
    omega

end DimensionGrowth
