/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.GoodPrimes
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Quantitative prime retention in the strong coefficient-height cutoff. The pool is independent of the
point, whereas the list of certificates to avoid may change at every
point. Counting incidences recovers the original set with one factor two. -/

public noncomputable section
open Filter NumberField
open scoped BigOperators Classical
namespace DimensionGrowth

/-- Half of the degree-one dyad avoids even a growing list of nonzero
certificates. Its cardinal exponent γ must be strictly below the prime
exponent β. All thresholds are fixed before the list. -/
theorem degreeOnePrimes_keepHalf (primes : Claim.primeIdealEstimates) (K : Type) [Field K] [NumberField K]
    {β γ H A : ℝ} (hb : 0 < β) (gap : γ < β) (hH : 0 < H) (hA : 0 < A) :
    ∀ᶠ B : ℝ in atTop, let Q := degreeOnePrimes K (B^β)
    Q.Nonempty ∧ ∀ S : Finset (𝓞 K), (S.card:ℝ) ≤ H*B^γ →
      (∀ a ∈ S, a ≠ 0 ∧ ((Ideal.span {a}).absNorm:ℝ) ≤ B^A) →
      Q.card ≤ 2*(Q.filter (fun I ↦ ∀ a ∈ S, a ∉ I)).card := by
  let D := 2*A*H/β
  have dp : 0 < D := div_pos (by positivity) hb
  have lower := (tendsto_rpow_atTop hb).eventually
    (degreeOnePrimes_powerLower K primes ((div_lt_one hb).mpr gap) D)
  filter_upwards [eventually_gt_atTop (1:ℝ),lower] with B big poolBound
  intro Q
  let X := B^β
  have bp := zero_lt_one.trans big
  have px : 0 < X := Real.rpow_pos_of_pos bp _
  rw [← Real.rpow_mul bp.le,show β*(γ/β)=γ by field_simp] at poolBound
  change D*B^γ ≤ (Q.card:ℝ) at poolBound
  have nonempty : Q.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp ((mul_pos dp (Real.rpow_pos_of_pos bp _)).trans_le poolBound))
  refine ⟨nonempty,?_⟩
  intro S num norms
  let good (I : Ideal (𝓞 K)) := ∀ a ∈ S, a ∉ I
  let bad := Q.filter (fun I ↦ ¬good I)
  let a := ∏ u ∈ S, u
  have nz : a ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun u hu ↦ (norms u hu).1)
  have mem (I) (h : I ∈ Q) : I ∈ primeDyad K X ∧ I.absNorm.Prime := by
    simpa [Q,degreeOnePrimes,X] using h
  have divides (I) (h : I ∈ bad) : a ∈ I := by
    obtain ⟨hi,out⟩ := Finset.mem_filter.mp h
    apply ((mem I hi).1.2.1.prod_mem_iff_exists_mem S).mpr
    by_contra! no
    exact out no
  have cost := certificate_product_bound K px.le bad (fun I h ↦ (mem I (Finset.mem_filter.mp h).1).1) a nz divides
  have product : ((Ideal.span {a}).absNorm:ℝ) ≤ (B^A)^S.card := by
    rw [show Ideal.span {a} = ∏ u ∈ S, Ideal.span {u} from (Ideal.prod_span_singleton S _).symm,map_prod,Nat.cast_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun u hu ↦ (norms u hu).2)).trans_eq (by simp)
  have loss := cost.trans product
  change (B^β)^bad.card ≤ (B^A)^S.card at loss
  rw [← Real.rpow_mul_natCast bp.le,← Real.rpow_mul_natCast bp.le,Real.rpow_le_rpow_left_iff big] at loss
  have split : ((Q.filter good).card:ℝ) + bad.card = Q.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := Q) (p := good)
  have compare : β*((bad.card:ℝ)*2) ≤ β*Q.card := calc
    _ = 2*(β*bad.card) := by ring
    _ ≤ 2*(A*(H*B^γ)) := mul_le_mul_of_nonneg_left
      (loss.trans (mul_le_mul_of_nonneg_left num hA.le)) (by norm_num)
    _ = β*(D*B^γ) := by dsimp only [D]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left poolBound hb.le
  have enough := (mul_le_mul_iff_right₀ hb).mp compare
  exact_mod_cast (by linarith : (Q.card:ℝ) ≤ 2*(Q.filter good).card)

/-- Averaging with point-dependent retained primes. The count at a prime
need only cover points retained by that prime. -/
theorem retainedPrime_average {α ι : Type*} (S : Finset α) (Q : Finset ι) (nonempty : Q.Nonempty)
    (keep : α → ι → Prop) [DecidableRel keep] {M : ℝ}
    (half : ∀ x ∈ S, Q.card ≤ 2*(Q.filter (keep x)).card)
    (each : ∀ q ∈ Q, ((S.filter (fun x ↦ keep x q)).card:ℝ) ≤ M) :
    (S.card:ℝ) ≤ 2*M := by
  have count : ∑ x ∈ S, (Q.filter (keep x)).card = ∑ q ∈ Q, (S.filter (fun x ↦ keep x q)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have total : S.card*Q.card ≤ 2*∑ q ∈ Q, (S.filter (fun x ↦ keep x q)).card := calc
    _ = ∑ _x ∈ S, Q.card := by simp
    _ ≤ ∑ x ∈ S, 2*(Q.filter (keep x)).card := Finset.sum_le_sum half
    _ = _ := by rw [← Finset.mul_sum,count]
  have sum := Finset.sum_le_sum each
  rw [Finset.sum_const,nsmul_eq_mul] at sum
  apply (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr nonempty) : 0 < (Q.card:ℝ))).mp
  calc
    _ ≤ 2*∑ q ∈ Q, ((S.filter (fun x ↦ keep x q)).card:ℝ) := by exact_mod_cast total
    _ ≤ 2*((Q.card:ℝ)*M) := mul_le_mul_of_nonneg_left sum (by norm_num)
    _ = _ := by ring

end DimensionGrowth
