/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularPlanePrimeFamily
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! For n-dimensional hypersurfaces, one polylogarithmic dyad supplies
enough total norm to interpolate the points of high multiplicity while
each of its primes clears the single-class determinant bound. -/

public noncomputable section
open NumberField Module
open scoped Classical
namespace DimensionGrowth

/-- High-multiplicity interpolation at degree t ≤ D(1+log B)^n.
The number of degree-t columns is binom(t+n+1,n+1). -/
theorem hypersurfaceInterpolation_logBound (K : Type) [Field K] [NumberField K]
    (n : ℕ) {A B D : ℝ} {t : ℕ} (aOne : 1≤A) (bTwo : 2≤B) (dOne : 1≤D) (tOne : 1≤t)
    (small : (t:ℝ)≤D*(1+Real.log B)^n) :
    let L := 1+Real.log B; let s := (t+(n+1)).choose (n+1)
    let c := ((n:ℝ)+2)*Real.log 2*(finrank ℚ K:ℝ)+Real.log A+1
    Real.log ((s.factorial:ℝ)^finrank ℚ K*(A*B)^(t*s))≤
      (D*(D+n+1)^(n+1)*c)*L^(n*(n+2)+1) := by
  intro L s c
  have lp : 1≤L := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have lpow := one_le_pow₀ (n:=n) lp
  have np : (0:ℝ)≤n := Nat.cast_nonneg _
  have cp : 0≤c := by dsimp only [c]; positivity [Real.log_nonneg (show (1:ℝ)≤2 by norm_num),Real.log_nonneg aOne]
  have base : (t:ℝ)+(n+1)≤(D+n+1)*L^n := by
    have extra := le_mul_of_one_le_right (show (0:ℝ)≤n+1 by linarith) lpow
    linarith only [small,extra]
  have count : (s:ℝ)≤(D+n+1)^(n+1)*(L^n)^(n+1) := by
    rw [←mul_pow]
    exact (by exact_mod_cast Nat.choose_le_pow (t+(n+1)) (n+1) :
      (s:ℝ)≤((t:ℝ)+(n+1))^(n+1)).trans (pow_le_pow_left₀ (by positivity) base _)
  have fac := mul_le_mul_of_nonneg_left (evaluationMinor_logFactorial (n:=n+1) (m:=s) tOne le_rfl)
    (Nat.cast_nonneg (finrank ℚ K) (α:=ℝ))
  have grow : ((n:ℝ)+2)*Real.log 2*(finrank ℚ K:ℝ)+Real.log A+Real.log B ≤ c*L := by
    have raw := le_mul_of_one_le_right (show 0≤((n:ℝ)+2)*Real.log 2*(finrank ℚ K:ℝ)+Real.log A by
      positivity [Real.log_nonneg (show (1:ℝ)≤2 by norm_num),Real.log_nonneg aOne]) lp
    dsimp only [c,L] at *; linarith only [raw]
  have width := mul_le_mul small count (Nat.cast_nonneg _) (mul_nonneg (zero_le_one.trans dOne) (zero_le_one.trans lpow))
  have ap := zero_lt_one.trans_le aOne
  have bp : 0<B := by linarith
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_mul ap.ne' bp.ne',Nat.cast_mul]
  push_cast at fac
  calc
    _ ≤ ((t:ℝ)*s)*(((n:ℝ)+2)*Real.log 2*(finrank ℚ K:ℝ)+Real.log A+Real.log B) := by linarith only [fac]
    _ ≤ ((D*L^n)*((D+n+1)^(n+1)*(L^n)^(n+1)))*(c*L) :=
      (mul_le_mul_of_nonneg_left grow (by positivity)).trans (mul_le_mul_of_nonneg_right width (mul_nonneg cp (zero_le_one.trans lp)))
    _ = _ := by rw [show n*(n+2)+1=(n+n*(n+1))+1 by ring,pow_succ,pow_add,←pow_mul]; ring

/-- The dyad, its length bound, and the admissible total log norm are
fixed before the degree or coefficients of the hypersurface are chosen. -/
theorem hypersurfaceInterpolation_primes (K : Type) [Field K] [NumberField K]
    (n : ℕ) {A D : ℝ} (aOne : 1≤A) (dOne : 1≤D) :
    ∃ M≥(1:ℝ), ∀ B : ℝ, 2≤B → let L := 1+Real.log B; let e := n*(n+2)+1; let Q := M*L^e
      ∃ S : Finset (Ideal (𝓞 K)), (S.card:ℝ)≤Q ∧
        (∀ P∈S, P∈primeDyad K Q ∧ A<P.absNorm ∧
          4*(((n:ℝ)+2)*Real.log 2*(finrank ℚ K:ℝ)+Real.log A+1)<Real.log P.absNorm) ∧
        ∀ t : ℕ, 1≤t → (t:ℝ)≤D*L^n → let s := (t+(n+1)).choose (n+1)
          (s.factorial:ℝ)^finrank ℚ K*(A*B)^(t*s)<∏ P∈S, (P.absNorm:ℝ) := by
  obtain ⟨Q₀,three,select⟩ := primeDyad_thinAvoidDegree K
  let c := ((n:ℝ)+2)*Real.log 2*(finrank ℚ K:ℝ)+Real.log A+1
  let H := D*(D+n+1)^(n+1)*c
  let M := max (max Q₀ (A+1)) (max (Real.exp (4*c)+1) (8*(H+1)))
  have aM : A<M := (lt_add_one _).trans_le ((le_max_right ..).trans (le_max_left ..))
  have qM : Q₀≤M := (le_max_left ..).trans (le_max_left ..)
  have eM : Real.exp (4*c)<M := (lt_add_one _).trans_le ((le_max_left ..).trans (le_max_right ..))
  have hM : 8*(H+1)≤M := (le_max_right ..).trans (le_max_right ..)
  have cp : 0≤c := by dsimp only [c]; positivity [Real.log_nonneg (show (1:ℝ)≤2 by norm_num),Real.log_nonneg aOne]
  have hp : 0≤H := by dsimp only [H]; positivity [zero_le_one.trans dOne]
  refine ⟨M,aOne.trans aM.le,?_⟩
  intro B two L e Q
  have bo : 1≤B := by linarith
  have lOne : 1≤L := le_add_of_nonneg_right (Real.log_nonneg bo)
  have grow := one_le_pow₀ (n:=e) lOne
  have mq : M≤Q := le_mul_of_one_le_right (zero_le_one.trans (aOne.trans aM.le)) grow
  let E := H*L^e
  have ep : 0≤E := mul_nonneg hp (zero_le_one.trans grow)
  have h := mul_le_mul_of_nonneg_right hM (zero_le_one.trans grow)
  have fits : E+(finrank ℚ K:ℝ)*Real.log (1:ℕ)<Q/8 := by
    simp only [Nat.cast_one,Real.log_one,mul_zero,add_zero]
    dsimp only [E,Q]
    linarith only [h,grow]
  obtain ⟨S,primes,card,mass⟩ := select (by decide : 0<1) (qM.trans mq) ep fits
  have pos (P) (hP : P∈S) : 0<(P.absNorm:ℝ) := ((zero_lt_one.trans_le aOne).trans aM).trans_le
    (mq.trans (primes P hP).1.2.2.1)
  refine ⟨S,card.trans ?_,fun P hP ↦ ⟨(primes P hP).1,aM.trans_le (mq.trans (primes P hP).1.2.2.1),
    (Real.lt_log_iff_exp_lt (pos P hP)).mpr (eM.trans_le (mq.trans (primes P hP).1.2.2.1))⟩,?_⟩
  · dsimp only [E,Q]
    linarith only [h,grow,mul_nonneg hp (zero_le_one.trans grow)]
  · intro t tOne small s
    apply (Real.log_lt_log_iff (by positivity [zero_lt_one.trans_le aOne,zero_lt_one.trans_le bo])
      (Finset.prod_pos pos)).mp
    rw [Real.log_prod (s:=S) (fun P hP ↦ (pos P hP).ne')]
    exact (hypersurfaceInterpolation_logBound K n aOne two dOne tOne small).trans_lt mass

end DimensionGrowth
