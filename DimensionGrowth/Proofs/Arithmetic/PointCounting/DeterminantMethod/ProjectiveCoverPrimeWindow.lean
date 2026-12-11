/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverPrimeMass
import Mathlib.Analysis.PSeries

/-! Prime summation for the sharp projective determinant. The full
range up to t is available because the local relative errors have
a summable logarithmic weight. -/

@[expose] public noncomputable section
open NumberField Finset
open scoped BigOperators Classical
namespace DimensionGrowth

variable (K : Type) [Field K] [NumberField K]

/-- The error O(q^(-1/2)) in the local leading constant costs O_K(1)
when weighted by log(q)/q, uniformly in every finite set of primes. -/
theorem projectivePrime_sqrtError :
    ∃ C ≥ (0:ℝ), ∀ S : Finset (Ideal (𝓞 K)), (∀ P ∈ S, P ≠ ⊥ ∧ P.IsPrime) →
      ∑ P ∈ S, Real.log P.absNorm / ((P.absNorm:ℝ)*Real.sqrt P.absNorm) ≤ C := by
  let rank : ℝ := Module.finrank ℤ (𝓞 K)
  let w (p : ℕ) := (p:ℝ)^(-(5/4):ℝ)
  have wp (p : ℕ) : 0 ≤ w p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have conv : Summable w := Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨4*(rank*∑' p,w p),mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg wp)),?_⟩
  intro S primes
  let p (P : Ideal (𝓞 K)) := (P.under ℤ).absNorm
  let T := S.image p
  have term (P) (hP : P ∈ S) : Real.log P.absNorm / ((P.absNorm:ℝ)*Real.sqrt P.absNorm) ≤ 4*w (p P) := by
    obtain ⟨np,prime⟩ := primes P hP
    let : P.IsPrime := prime
    let : NeZero P := ⟨np⟩
    have below : (p P).Prime := Nat.absNorm_under_prime P
    have le : p P ≤ P.absNorm := (Nat.le_self_pow (P.inertiaDeg_pos ℤ).ne' _).trans_eq
      (Ideal.absNorm_pow_inertiaDeg (P.under ℤ) P)
    let q : ℝ := P.absNorm
    have qp : 0 < q := (Nat.cast_pos.mpr below.pos).trans_le (Nat.cast_le.mpr le)
    change Real.log q/(q*Real.sqrt q) ≤ _
    calc
      _ ≤ (q^(1/4:ℝ)/(1/4))/(q*Real.sqrt q) :=
        div_le_div_of_nonneg_right (Real.log_le_rpow_div qp.le (by norm_num)) (by positivity)
      _ = 4*q^(-(5/4):ℝ) := by
        rw [show -(5/4:ℝ)=1/4-(1+1/2) by norm_num,Real.rpow_sub qp,Real.rpow_add qp,
          Real.rpow_one,Real.sqrt_eq_rpow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr below.pos)
        (Nat.cast_le.mpr le) (by norm_num)) (by norm_num)
  calc _ ≤ ∑ P ∈ S, 4*w (p P) := sum_le_sum term
    _ = 4 * (∑ a ∈ T, ∑ P ∈ S.filter (fun P ↦ p P = a), w a) := by
      rw [←mul_sum]
      congr 1
      rw [←sum_fiberwise_of_maps_to (t:=T) (fun P hP ↦ mem_image_of_mem p hP) (fun P ↦ w (p P))]
      exact sum_congr rfl fun a _ ↦ sum_congr rfl fun P hP ↦ congrArg w (mem_filter.mp hP).2
    _ ≤ 4*(∑ a ∈ T,rank*w a) := by
      gcongr 4*(∑ a ∈ T,?_ )
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (primeIdeal_fiber_card K S (fun P hP ↦ (primes P hP).2) _)) (wp _)
    _ ≤ _ := by
      rw [←mul_sum]
      gcongr
      exact conv.sum_le_tsum _ (fun a _ ↦ wp a)

/-- The linear rounding cost per row is summed by the prime-ideal
Chebyshev bound, for arbitrary subsets of the full range. -/
theorem projectivePrime_logSum :
    ∃ C ≥ (0:ℝ), ∀ t ≥ (1:ℝ), ∀ S : Finset (Ideal (𝓞 K)),
      (∀ P ∈ S, P ≠ ⊥ ∧ P.IsPrime ∧ (P.absNorm:ℝ) ≤ t) →
      ∑ P ∈ S, Real.log P.absNorm ≤ C*t := by
  let r : ℝ := Module.finrank ℤ (𝓞 K)
  refine ⟨r*(Real.log 4+4),mul_nonneg (Nat.cast_nonneg _) (by positivity),?_⟩
  intro t ht S primes
  let e : Ideal (𝓞 K) ↪ ((_: Ideal (𝓞 K)) × ℕ) := ⟨fun P ↦ ⟨P,1⟩,fun _ _ eq ↦ congrArg Sigma.fst eq⟩
  have sub : S.map e ⊆ primeIdealPowersUpTo K t := by
    rintro _ h
    obtain ⟨P,hP,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨np,prime,cut⟩ := primes P hP
    exact (mem_primeIdealPowersUpTo K t P 1).mpr ⟨np,prime,le_rfl,by simpa using cut⟩
  have sum := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun z ↦ Real.log (z.1.absNorm:ℝ)) sub
    (fun z hz _ ↦ by
      obtain ⟨_,hp,_,_⟩ := (mem_primeIdealPowersUpTo K t z.1 z.2).mp hz
      have np := ((mem_primeIdealPowersUpTo K t z.1 z.2).mp hz).1
      exact Real.log_nonneg (by exact_mod_cast (by decide : 1 ≤ 2).trans (primeIdeal_two_le_norm K np hp)))
  rw [Finset.sum_map] at sum
  exact sum.trans ((primeIdealPowers_chebyshev K ht).trans_eq (mul_assoc ..).symm)

/-- After discarding low norms and the prime divisors of one certificate,
all four estimates concern the same set of primes. The constant in the
loss in front of log(1+log h) stays exactly one. -/
theorem projectivePrime_fullWindow (A : ℝ) (one : 1 ≤ A) :
    ∃ C ≥ (0:ℝ), ∀ h ≥ (1:ℝ), ∀ D ≥ (0:ℝ), ∀ a : 𝓞 K,
      (∀ S : Finset (Ideal (𝓞 K)), (∀ P ∈ S, P ≠ ⊥ ∧ P.IsMaximal) →
        ∑ P ∈ S.filter (fun P ↦ a ∈ P), Real.log P.absNorm/P.absNorm ≤ Real.log (1+Real.log h)+D) →
      ∀ t ≥ (1:ℝ), ∃ S : Finset (Ideal (𝓞 K)),
        (∀ P ∈ S, P ≠ ⊥ ∧ P.IsMaximal ∧ a ∉ P ∧ A < (P.absNorm:ℝ) ∧ (P.absNorm:ℝ) ≤ t) ∧
        Real.log t - Real.log (1+Real.log h) - (C+D) ≤ ∑ P ∈ S, Real.log P.absNorm/P.absNorm ∧
        ∑ P ∈ S, Real.log P.absNorm / ((P.absNorm:ℝ)*Real.sqrt P.absNorm) ≤ C ∧
        ∑ P ∈ S, Real.log P.absNorm ≤ C*t := by
  obtain ⟨c,cp,mertens⟩ := primeIdeal_firstMertens K
  obtain ⟨E,ep,err⟩ := projectivePrime_sqrtError K
  obtain ⟨G,gp,cheb⟩ := projectivePrime_logSum K
  let C := 2*c+Real.log A+E+G
  have a0 := Real.log_nonneg one
  refine ⟨C,by dsimp only [C]; linarith,?_⟩
  intro h ho D dp a excludes t ht
  let T := (primesUpTo_finite K t).toFinset
  let L := (primesUpTo_finite K A).toFinset
  let U := T.filter (fun P ↦ A < (P.absNorm:ℝ))
  let S := U.filter (fun P ↦ a ∉ P)
  let w (P : Ideal (𝓞 K)) := Real.log P.absNorm/P.absNorm
  have posW (P) : 0 ≤ w P := by
    by_cases z : P.absNorm=0
    · simp [w,z]
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z)) (Nat.cast_nonneg _)
  have mem (P) (hP : P ∈ T) := (primesUpTo_finite K t).mem_toFinset.mp hP
  have data (P) (hP : P ∈ S) : P ≠ ⊥ ∧ P.IsMaximal ∧ a ∉ P ∧ A < (P.absNorm:ℝ) ∧ (P.absNorm:ℝ) ≤ t := by
    obtain ⟨u,avoid⟩ := Finset.mem_filter.mp hP
    obtain ⟨inT,above⟩ := Finset.mem_filter.mp u
    obtain ⟨np,hp,cut⟩ := mem P inT
    exact ⟨np,hp.isMaximal np,avoid,above,cut⟩
  have ms (x : ℝ) (hx : 1 ≤ x) :
      |(∑ P ∈ (primesUpTo_finite K x).toFinset, w P) - Real.log x| ≤ c := by
    have b := mertens x hx
    rwa [finsum_mem_eq_finite_toFinset_sum _ (primesUpTo_finite K x)] at b
  have sub : T.filter (fun P ↦ ¬ A < (P.absNorm:ℝ)) ⊆ L := by
    intro P hP
    obtain ⟨inT,below⟩ := Finset.mem_filter.mp hP
    exact (primesUpTo_finite K A).mem_toFinset.mpr ⟨(mem P inT).1,(mem P inT).2.1,le_of_not_gt below⟩
  have small := (Finset.sum_le_sum_of_subset_of_nonneg (f:=w) sub (fun P _ _ ↦ posW P)).trans
    (sub_le_iff_le_add.mp (abs_le.mp (ms A one)).2)
  have bad := excludes U fun P hP ↦ by
    obtain ⟨np,hp,_⟩ := mem P (Finset.mem_filter.mp hP).1
    exact ⟨np,hp.isMaximal np⟩
  have partT := Finset.sum_filter_add_sum_filter_not T (fun P ↦ A < (P.absNorm:ℝ)) w
  have partU := Finset.sum_filter_add_sum_filter_not U (fun P ↦ a ∈ P) w
  have total := (abs_le.mp (ms t ht)).1
  refine ⟨S,data,?_,?_,?_⟩
  · change Real.log t-Real.log (1+Real.log h)-(C+D) ≤ ∑ P ∈ S, w P
    change (∑ P ∈ U,w P)+_ = ∑ P ∈ T,w P at partT
    change _+(∑ P ∈ S,w P) = ∑ P ∈ U,w P at partU
    change (∑ P ∈ U.filter (fun P ↦ a ∈ P),w P) ≤ _ at bad
    dsimp only [C]
    linarith only [bad,small,partT,partU,total,ep,gp]
  · exact (err S (fun P hP ↦ ⟨(data P hP).1,(data P hP).2.1.isPrime⟩)).trans
      (by dsimp only [C]; linarith)
  · apply (cheb t ht S (fun P hP ↦ ⟨(data P hP).1,(data P hP).2.1.isPrime,(data P hP).2.2.2.2⟩)).trans
    exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (zero_le_one.trans ht)

end DimensionGrowth
