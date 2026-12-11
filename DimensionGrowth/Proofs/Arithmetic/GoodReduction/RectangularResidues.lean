/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxCutoff
import Mathlib.RingTheory.Coprime.Lemmas

/-! Reduction modulo a rational integer in the ring of integers of a fixed number field. -/

public noncomputable section
open Module NumberField
namespace DimensionGrowth

/-- Representatives modulo q are obtained by ordinary integer division in
a fixed integral basis. Their size at every infinite place is O_K(q). -/
theorem boundedRationalModulusResidues (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1:ℝ), ∀ (q : ℕ), q ≠ 0 → ∀ x : 𝓞 K, ∃ b : 𝓞 K,
      (q : 𝓞 K) ∣ x-b ∧ ∀ v : InfinitePlace K, v (b:K) ≤ C*q := by
  let basis := finBasis ℤ (𝓞 K)
  let e := basis.equivFun
  obtain ⟨C, hc, compareBasis⟩ := basisWidth_comparison basis
  refine ⟨C, hc, ?_⟩
  intro q nz x
  have pq : 0 < (q:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero nz
  let b := e.symm fun i ↦ e x i % q
  let y := e.symm fun i ↦ e x i / q
  refine ⟨b, ⟨y, ?_⟩, (compareBasis b q (Nat.cast_nonneg _)).2 ?_⟩
  · rw [← show (q:ℤ) • y = (q:𝓞 K)*y by simp [zsmul_eq_mul]]
    apply e.injective
    ext i
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, b, y, LinearEquiv.apply_symm_apply, smul_eq_mul]
    linarith only [Int.emod_add_mul_ediv (e x i) (q:ℤ)]
  · intro i
    change |(e b i:ℝ)| ≤ _
    rw [show e b i = e x i % q from congrFun (e.apply_symm_apply _) i]
    rw [abs_of_nonneg (by exact_mod_cast Int.emod_nonneg (e x i) pq.ne')]
    exact_mod_cast (Int.emod_lt_of_pos (e x i) pq).le

/-- If q is coprime to the absolute norm of z, multiplication by z is
invertible modulo q even when q splits in K. -/
theorem boundedPivotResidue {K : Type} [Field K] [NumberField K] {q : ℕ} {x z : 𝓞 K}
    {C : ℝ} (lifts : ∀ y : 𝓞 K, ∃ b : 𝓞 K, (q : 𝓞 K) ∣ y-b ∧ ∀ v : InfinitePlace K, v (b:K) ≤ C*q)
    (coprime : q.Coprime (Ideal.span {z}).absNorm) :
    ∃ b : 𝓞 K, (q : 𝓞 K) ∣ x-b*z ∧ ∀ v : InfinitePlace K, v (b:K) ≤ C*q := by
  have divides : z ∣ ((Ideal.span {z}).absNorm : 𝓞 K) :=
    Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _)
  obtain ⟨s,t,bezout⟩ := (coprime.symm.cast (R := 𝓞 K)).of_isCoprime_of_dvd_left divides
  obtain ⟨b,⟨h,residue⟩,bound⟩ := lifts (x*s)
  exact ⟨b, ⟨x*t+h*z, by linear_combination z*residue-x*bezout⟩, bound⟩

/-- A shear followed by division by q turns a relative side T into a
side of width (1+C)^r R while preserving integrality. -/
theorem rationalShear_width {K : Type} [Field K] [NumberField K] {q : ℕ} (pq : 0 < q)
    {x z b : 𝓞 K} (divides : (q:𝓞 K) ∣ x-b*z) {R T C : ℝ} (positive : 0 < R) (hc : 0 ≤ C)
    (widthX : integralWidth (x:K) T) (widthZ : integralWidth (z:K) R)
    (bound : ∀ v : InfinitePlace K, v (b:K) ≤ C*q) (scale : T ≤ (q:ℝ)^(finrank ℚ K)*R) :
    integralWidth (((x:K)-b*z)/q) ((1+C)^(finrank ℚ K)*R) := by
  let r := finrank ℚ K
  let t := R^((r:ℝ)⁻¹)
  have tpos : 0 ≤ t := Real.rpow_nonneg positive.le _
  have power : t^r = R := Real.rpow_inv_natCast_pow positive.le finrank_pos.ne'
  obtain ⟨y, hy⟩ := divides
  have eq : ((x:K)-b*z)/q = y := (div_eq_iff (by exact_mod_cast pq.ne' : (q:K) ≠ 0)).mpr (by
    rw [mul_comm (y:K)]
    simpa only [RingOfIntegers.coe_eq_algebraMap, map_sub, map_mul, map_natCast] using congrArg (algebraMap (𝓞 K) K) hy)
  refine ⟨eq ▸ y.property, fun v ↦ ?_⟩
  have vx : v (x:K) ≤ q*t := le_of_pow_le_pow_left₀ finrank_pos.ne' (mul_nonneg (Nat.cast_nonneg q) tpos)
    ((widthX.2 v).trans (scale.trans_eq (by rw [mul_pow, power])))
  have vz : v (z:K) ≤ t := le_of_pow_le_pow_left₀ finrank_pos.ne' tpos ((widthZ.2 v).trans_eq power.symm)
  have point : v (((x:K)-b*z)/q) ≤ (1+C)*t := by
    rw [map_div₀, v.map_natCast, div_le_iff₀ (by exact_mod_cast pq : (0:ℝ) < q)]
    refine (v.val.sub_le_add _ _).trans ?_
    rw [map_mul]
    calc
      _ ≤ (q:ℝ)*t+(C*q)*t := add_le_add vx (mul_le_mul (bound v) vz (apply_nonneg ..) (by positivity))
      _ = _ := by ring
  calc
    _ ≤ ((1+C)*t)^r := pow_le_pow_left₀ (apply_nonneg ..) point _
    _ = _ := by rw [mul_pow, power]

end DimensionGrowth
