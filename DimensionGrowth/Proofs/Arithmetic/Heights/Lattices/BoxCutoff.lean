/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ProductPoisson
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! One real compact product weight for both sides of the two-prime argument. -/

public noncomputable section
open NumberField FourierTransform
open scoped Classical SchwartzMap

namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K] {r n : ℕ}

/-- Uniform comparison of the integer coordinates and all archimedean
absolute values. Both constants refer to the same fixed integral basis. -/
theorem basisWidth_comparison (b : Module.Basis (Fin r) ℤ (𝓞 K)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (x : 𝓞 K) (t : ℝ), 0 ≤ t →
      ((∀ v : InfinitePlace K, v (x:K) ≤ t) → ∀ j, |(b.equivFun x j:ℝ)| ≤ A*t) ∧
      ((∀ j, |(b.equivFun x j:ℝ)| ≤ t) → ∀ v : InfinitePlace K, v (x:K) ≤ A*t) := by
  obtain ⟨e, he⟩ := traceCoset_coordinates b 0
  let c (j : Fin r) := ((e (Pi.single j 1)):K)
  have hc (j : Fin r) (x : 𝓞 K) :
      Algebra.trace ℚ K (c j*(x:K)) = (b.equivFun x j:ℚ) := by
    rw [trace_mul_eq_sum_basis b]
    simp [c, he, Pi.single_apply, mul_ite]
  let M (j : Fin r) := ∑ σ : K →ₐ[ℚ] ℂ, ‖σ (c j)‖
  let N (v : InfinitePlace K) := ∑ j, v (b j:K)
  let A := 1+(∑ j, M j)+(∑ v, N v)
  have hM (j) : 0 ≤ M j := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
  have hN (v) : 0 ≤ N v := Finset.sum_nonneg (fun _ _ ↦ apply_nonneg ..)
  have hMs := Finset.sum_nonneg (s := Finset.univ) (fun j _ ↦ hM j)
  have hNs := Finset.sum_nonneg (s := Finset.univ) (fun v _ ↦ hN v)
  refine ⟨A, by dsimp only [A]; linarith, ?_⟩
  intro x t ht
  constructor
  · intro hx j
    have htr : (b.equivFun x j:ℂ) = ∑ σ : K →ₐ[ℚ] ℂ, σ (c j*(x:K)) := by
      rw [← trace_eq_sum_embeddings ℂ, hc]
      simp
    have hMA : M j ≤ A := by
      dsimp only [A]
      linarith [Finset.single_le_sum (fun j _ ↦ hM j) (Finset.mem_univ j)]
    calc
      _ = ‖(b.equivFun x j:ℂ)‖ := by simp
      _ ≤ ∑ σ : K →ₐ[ℚ] ℂ, ‖σ (c j*(x:K))‖ := htr ▸ norm_sum_le ..
      _ ≤ ∑ σ : K →ₐ[ℚ] ℂ, ‖σ (c j)‖*t := Finset.sum_le_sum (fun σ _ ↦ by
        rw [map_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (hx (InfinitePlace.mk σ.toRingHom)) (norm_nonneg _))
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hMA ht
  · intro hx v
    have hsum : (x:K) = ∑ j, (b.equivFun x j:K)*(b j:K) := by
      simpa only [RingOfIntegers.coe_eq_algebraMap, map_sum, zsmul_eq_mul, map_mul, map_intCast] using
        congrArg (algebraMap (𝓞 K) K) (b.sum_equivFun x).symm
    have hNA : N v ≤ A := by
      dsimp only [A]
      linarith [Finset.single_le_sum (fun v _ ↦ hN v) (Finset.mem_univ v)]
    calc
      _ ≤ ∑ j, v ((b.equivFun x j:K)*(b j:K)) := hsum ▸ v.val.sum_le _ _
      _ ≤ ∑ j, t*v (b j:K) := Finset.sum_le_sum (fun j _ ↦ by
        rw [map_mul, v.map_intCast]
        exact mul_le_mul_of_nonneg_right (by simpa only [Int.norm_eq_abs] using hx j) (apply_nonneg ..))
      _ ≤ _ := by rw [← Finset.mul_sum, mul_comm A]; exact mul_le_mul_of_nonneg_left hNA ht

/-- A nonnegative compact bump in integer-basis coordinates, equal to one
on the original box, with support in a fixed enlarged relative box. The same
function has a complex Schwartz realization for the Poisson formula. -/
theorem integralBasisCutoff (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) :
    ∃ (u : ℝ → ℝ) (w : 𝓢(ℝ, ℂ)) (M : ℝ), HasCompactSupport u ∧ 1 ≤ M ∧
      (∀ z, w z = (u z:ℂ) ∧ 0 ≤ u z ∧ u z ≤ 1) ∧
      ∀ (n : ℕ) (t : ℝ), 0 < t →
        let W := fun x : Vec (𝓞 K) n ↦ ∏ i, ∏ j, u ((b.equivFun (x i) j:ℝ)/t)
        (Function.support W).Finite ∧
          (∀ x, (∀ i, integralWidth (x i:K) (t^(Module.finrank ℚ K))) → W x = 1) ∧
          (∀ x, W x ≠ 0 → ∀ i, integralWidth (x i:K) (M*t^(Module.finrank ℚ K))) := by
  let d := Module.finrank ℚ K
  obtain ⟨A, hA, hb⟩ := basisWidth_comparison b
  let u : ContDiffBump (0:ℝ) := ⟨A, A+1, zero_lt_one.trans_le hA, by linarith⟩
  have hs : HasCompactSupport (fun z : ℝ ↦ (u z:ℂ)) := u.hasCompactSupport.comp_left Complex.ofReal_zero
  let w := hs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp u.contDiff)
  let M := (A*(A+1))^d
  have hM : 1 ≤ M := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hA (by linarith))
  refine ⟨u, w, M, u.hasCompactSupport, hM, fun z ↦ ⟨rfl, u.nonneg, u.le_one⟩, ?_⟩
  intro n t ht W
  have houter (x) (hx : W x ≠ 0) (i) : integralWidth (x i:K) (M*t^d) := by
    have hi := (Finset.prod_ne_zero_iff.mp hx) i (Finset.mem_univ i)
    have hcoord (j) := (Finset.prod_ne_zero_iff.mp hi) j (Finset.mem_univ j)
    have hbnd (j) : |(b.equivFun (x i) j:ℝ)| ≤ (A+1)*t := by
      have hlt := lt_of_not_ge (fun h ↦ hcoord j (u.zero_of_le_dist h))
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht] at hlt
      exact ((div_lt_iff₀ ht).mp hlt).le
    refine ⟨(x i).isIntegral_coe, fun v ↦ ?_⟩
    have h := ((hb (x i) ((A+1)*t) (by positivity)).2 hbnd v)
    exact (pow_le_pow_left₀ (apply_nonneg ..) h d).trans_eq (by rw [← mul_assoc, mul_pow])
  have hfin : {z : 𝓞 K | integralWidth (z:K) (M*t^d)}.Finite := by
    simpa using (idealCosetWidth_card (⊤ : Ideal (𝓞 K))
      top_ne_bot 0 (M*t^d) (mul_nonneg (zero_le_one.trans hM) (pow_nonneg ht.le _))).1
  refine ⟨(Fintype.piFinset (fun _ : Fin n ↦ hfin.toFinset)).finite_toSet.subset
    (fun x hx ↦ Fintype.mem_piFinset.mpr (fun i ↦ hfin.mem_toFinset.mpr (houter x hx i))), ?_, houter⟩
  intro x hx
  apply Finset.prod_eq_one
  intro i _
  apply Finset.prod_eq_one
  intro j _
  apply u.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos ht]
  exact (div_le_iff₀ ht).mpr ((hb (x i) t ht.le).1
    (fun v ↦ le_of_pow_le_pow_left₀ (Nat.ne_of_gt Module.finrank_pos) ht.le ((hx i).2 v)) j)

omit [NumberField K] in
/-- The finite real weight required by Cauchy--Schwarz and the complex
product weight used in Poisson summation give exactly the same correlation
for each original displacement. In particular g can be the centered indicator. -/
theorem finiteCutoffCorrelation (b : Module.Basis (Fin r) ℤ (𝓞 K)) (u : ℝ → ℝ)
    (w : 𝓢(ℝ, ℂ)) (hw : ∀ z, w z = (u z:ℂ)) (Q : Ideal (𝓞 K))
    (g : Vec (𝓞 K ⧸ Q) n → ℝ) (t : ℝ) (ht : 0 < t) :
    let red := fun x : Vec (𝓞 K) n ↦ fun i ↦ Ideal.Quotient.mk Q (x i)
    let W := fun x : Vec (𝓞 K) n ↦ ∏ i, ∏ j, u ((b.equivFun (x i) j:ℝ)/t)
    (Function.support W).Finite →
      ∃ f : Vec (𝓞 K) n →₀ ℝ, (∀ x, f x = W x*g (red x)) ∧
        ∀ h : Vec (𝓞 K) n, ((∑ x ∈ f.support, f (x+h)*f x : ℝ):ℂ) =
          ∑' x : Vec (𝓞 K) n,
            (∏ i, ∏ j, scaledCorrelationWeight w t ht (b.equivFun (h i) j) (b.equivFun (x i) j)) *
              ((g (red x+red h):ℂ) * (g (red x):ℂ)) := by
  intro red W hfin
  let f := Finsupp.ofSupportFinite (fun x ↦ W x*g (red x))
    (hfin.subset (fun x hx ↦ left_ne_zero_of_mul (show W x*g (red x) ≠ 0 from hx)))
  refine ⟨f, fun _ ↦ rfl, ?_⟩
  intro h
  have he (x : Vec (𝓞 K) n) :
      (∏ i, ∏ j, scaledCorrelationWeight w t ht (b.equivFun (h i) j) (b.equivFun (x i) j)) *
        ((g (red x+red h):ℂ) * (g (red x):ℂ)) = ((f (x+h)*f x:ℝ):ℂ) := by
    have hr : red (x+h) = red x+red h := by funext i; exact map_add (Ideal.Quotient.mk Q) _ _
    change _ = ((W (x+h)*g (red (x+h))*(W x*g (red x)):ℝ):ℂ)
    simp only [W, hr, Pi.add_apply, map_add, Int.cast_add, scaledCorrelationWeight_apply,
      smul_eq_mul, hw, div_eq_inv_mul, Finset.prod_mul_distrib, Complex.ofReal_mul, Complex.ofReal_prod]
    ring
  simp_rw [he]
  rw [tsum_eq_sum (s := f.support)]
  · simp
  · intro x hx
    simp [Finsupp.notMem_support_iff.mp hx]

end DimensionGrowth
