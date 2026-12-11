/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.WeightedAffineHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.IncidenceHeights

/-! The evaluation tuple of an integral affine cubic on any finite
list of integral arguments of house O(B^(1/[K:Q])). Its content contains
the divisibility contributed by every original coefficient. -/

public noncomputable section
open NumberField Module MvPolynomial
namespace DimensionGrowth

/-- Uniform upper bound for a nonzero tuple of affine cubic values.
The samples, their number, and the coefficient ideal may all vary. -/
theorem weightedCubic_valuesHeight (K : Type) [Field K] [NumberField K] (n : ℕ) (H : ℝ) (hH : 1 ≤ H) :
    ∃ C ≥ (1:ℝ), ∀ {ι : Type} [Fintype ι] (g : Poly (𝓞 K) n) (B : ℝ),
      g.totalDegree = 3 → 1 ≤ B → ∀ x : ι → Vec (𝓞 K) n,
      (∀ j i (v : InfinitePlace K), v (x j i : K) ≤ H * B^((finrank ℚ K:ℝ)⁻¹)) →
      (fun j ↦ eval (x j) g) ≠ 0 →
      Height.mulHeight (fun j ↦ (eval (x j) g : K)) ≤ C * B^3 * weightedCoefficientHeight g B := by
  classical
  let D := (Finsupp.finite_of_degree_le (σ := Fin n) 3).toFinset
  let c := max 1 ((D.card:ℝ)*H^3)
  let r := finrank ℚ K
  have hc : 1 ≤ c := le_max_left ..
  refine ⟨c^r,one_le_pow₀ hc,?_⟩
  intro ι inst g B deg unit x box nz
  let : Nonempty ι := ⟨(Function.ne_iff.mp nz).choose⟩
  let R := B^((r:ℝ)⁻¹)
  have pos : 0 < R := Real.rpow_pos_of_pos (zero_lt_one.trans_le unit) _
  have power : R^r = B := Real.rpow_inv_natCast_pow (zero_le_one.trans unit) finrank_pos.ne'
  let y (j : ι) := eval (x j) g
  let I := Ideal.span (Set.range g.coeff)
  let J := Ideal.span (Set.range y)
  let mon (j : ι) (e : Fin n →₀ ℕ) := e.prod fun i t ↦ (x j i)^t
  have expand (j) : y j = ∑ e ∈ g.support, g.coeff e * mon j e := by
    simpa only [y,mon,map_sum,eval_monomial] using congrArg (eval (x j)) g.as_sum
  have ideals : J ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [expand]
    exact I.sum_mem fun e _ ↦ I.mul_mem_right _ (Ideal.subset_span ⟨e,rfl⟩)
  have nJ : J ≠ ⊥ := by
    intro h
    apply nz
    funext j
    have mem : y j ∈ J := Ideal.subset_span ⟨j,rfl⟩
    rwa [h,Submodule.mem_bot] at mem
  have nI : I ≠ ⊥ := fun h ↦ nJ (eq_bot_iff.mpr (h ▸ ideals))
  have normPos : 0 < J.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp nJ)
  have normLe : (I.absNorm:ℝ) ≤ J.absNorm := by
    exact_mod_cast Nat.le_of_dvd normPos (Ideal.absNorm_dvd_absNorm_of_le ideals)
  have denom : 0 < (I.absNorm:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp nI)
  have subset : g.support ⊆ D := by
    intro e he
    simpa only [D,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,Finsupp.degree_eq_sum,
      Finsupp.sum_fintype e (fun _ a ↦ a) (fun _ ↦ rfl)] using (le_totalDegree he).trans deg.le
  have near (v : InfinitePlace K) (e) (mem : e ∈ g.support) :
      v (g.coeff e : K) * R^e.degree ≤ R^3 * weightedCubicLocal g R v := by
    have h := Finite.le_ciSup (fun e : g.support ↦ v (g.coeff e.val:K)*R^((e.val.degree:ℤ)-3)) ⟨e,mem⟩
    change v (g.coeff e:K)*R^((e.degree:ℤ)-3) ≤ weightedCubicLocal g R v at h
    rw [zpow_sub₀ pos.ne',zpow_natCast,show R^(3:ℤ) = R^3 from zpow_natCast R 3,
      ← mul_div_assoc,div_le_iff₀ (pow_pos pos 3),mul_comm (weightedCubicLocal g R v)] at h
    exact h
  obtain ⟨e₀,mem₀⟩ := support_nonempty.mpr (show g ≠ 0 by rintro rfl; simp at deg)
  have positive (v : InfinitePlace K) : 0 ≤ R^3 * weightedCubicLocal g R v :=
    (mul_nonneg (apply_nonneg ..) (pow_nonneg pos.le _)).trans (near v e₀ mem₀)
  have localBound (v : InfinitePlace K) (j : ι) : v (y j:K) ≤ c*(R^3 * weightedCubicLocal g R v) := by
    have entry (e) : v (mon j e:K) ≤ (H*R)^e.degree := by
      change v (algebraMap (𝓞 K) K (e.prod _)) ≤ _
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      simp only [map_prod,map_pow,Finsupp.degree_eq_sum]
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (apply_nonneg ..) _)
        (fun i _ ↦ pow_le_pow_left₀ (apply_nonneg ..) (box j i v) _)
    have term (e) (he : e ∈ g.support) :
        v ((g.coeff e * mon j e : 𝓞 K) : K) ≤ H^3*(R^3 * weightedCubicLocal g R v) := by
      have he3 : e.degree ≤ 3 := by
        simpa only [Finsupp.degree_eq_sum,Finsupp.sum_fintype e (fun _ a ↦ a) (fun _ ↦ rfl)]
          using (le_totalDegree he).trans deg.le
      change v (algebraMap (𝓞 K) K (_ * _)) ≤ _
      rw [map_mul,map_mul]
      calc
        _ ≤ v (g.coeff e:K) * (H*R)^e.degree := mul_le_mul_of_nonneg_left (entry e) (apply_nonneg ..)
        _ = H^e.degree*(v (g.coeff e:K)*R^e.degree) := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hH he3) (near v e he)
          (mul_nonneg (apply_nonneg ..) (pow_nonneg pos.le _)) (pow_nonneg (zero_le_one.trans hH) _)
    rw [expand,RingOfIntegers.coe_eq_algebraMap,map_sum]
    calc
      _ ≤ ∑ e ∈ g.support, v ((g.coeff e * mon j e : 𝓞 K):K) := v.val.sum_le _ _
      _ ≤ ∑ _ ∈ g.support, H^3*(R^3 * weightedCubicLocal g R v) := Finset.sum_le_sum term
      _ = ((g.support.card:ℝ)*H^3)*(R^3 * weightedCubicLocal g R v) := by simp [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
        (show (g.support.card:ℝ) ≤ D.card by exact_mod_cast Finset.card_le_card subset)
        (pow_nonneg (zero_le_one.trans hH) _)).trans (le_max_right ..)) (positive v)
  have height := integralTupleHeight y nz
  have pr : (R^3)^r = B^3 := by rw [← pow_mul,Nat.mul_comm,pow_mul,power]
  rw [weightedCubicHeight_factors g deg B,mul_div_assoc',le_div_iff₀ denom]
  calc
    _ ≤ Height.mulHeight (fun j ↦ (y j:K)) * J.absNorm :=
      mul_le_mul_of_nonneg_left normLe (Height.mulHeight_pos _).le
    _ = _ := height
    _ ≤ ∏ v : InfinitePlace K, (c*(R^3*weightedCubicLocal g R v))^v.mult := by
      apply Finset.prod_le_prod₀
      · intro v _
        exact pow_nonneg (Real.iSup_nonneg fun j ↦ apply_nonneg v (y j : K)) _
      · intro v _
        exact pow_le_pow_left₀ (Real.iSup_nonneg fun j ↦ apply_nonneg v (y j : K))
          (ciSup_le (localBound v)) _
    _ = _ := by
      simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq,
        show finrank ℚ K = r from rfl,pr,mul_assoc,R]

end DimensionGrowth
