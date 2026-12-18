/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.Statements
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

/-! Sum dyadic *ratios* to the first minimum. For a fixed ratio profile
one common enlargement exhausts the allowed product. Thus no summation
over the absolute size of the first minimum is necessary. -/
public noncomputable section
open scoped Classical
namespace DimensionGrowth.SharpBox

theorem ratioSeries (r m : ℕ) :
    (∑ j : Fin r → Fin m, (∏ i, (2:ℝ)^(j i).val)⁻¹) ≤ 2^r := by
  have bound : (∑ k : Fin m, ((2:ℝ)^k.val)⁻¹) ≤ 2 := by
    simp only [← inv_pow]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ ((2:ℝ)⁻¹)^i)]
    have h := geom_sum_mul ((2:ℝ)⁻¹) m
    linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹) m]
  simp only [←Finset.prod_inv_distrib]
  rw [←Fintype.prod_sum (fun (_ : Fin r) (j : Fin m) ↦ ((2:ℝ)^j.val)⁻¹), Fin.prod_const]
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ ↦ by positivity)) bound _

theorem ratioProfile {r m : ℕ} {H : ℝ} (hH : 1 ≤ H) (large : H < 2^m)
    (μ : Fin (r+1) → ℝ) (unit : 1 ≤ μ 0) (order : ∀ i, μ 0 ≤ μ i)
    (total : ∏ i, μ i ≤ H) :
    ∃ j : Fin (r+1) → Fin m,
      let R := fun i ↦ (2:ℝ)^(j i).val
      R 0 = 1 ∧ (∏ i, R i) ≤ H ∧
      ∀ i, 2*μ i ≤ 4*(H / ∏ i, R i)^((↑(r+1:ℕ):ℝ)⁻¹)*R i := by
  have pos := zero_lt_one.trans_le unit
  choose k lo hi using fun i ↦ exists_nat_pow_near ((one_le_div pos).mpr (order i))
    (by norm_num : (1:ℝ)<2)
  have level (i) : k i < m := by
    have term : μ i ≤ ∏ j, μ j := by
      rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      exact le_mul_of_one_le_left (pos.le.trans (order i))
        (Finset.one_le_prod₀ fun t _ ↦ unit.trans (order t))
    by_contra! ge
    exact large.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) ge).trans
      ((lo i).trans ((div_le_self (pos.le.trans (order i)) unit).trans (term.trans total))))
  let R := fun i ↦ (2:ℝ)^(k i)
  have j0 : k 0 = 0 := by
    by_contra nz
    have two : 2 ≤ R 0 := le_self_pow₀ (by norm_num) nz
    exact (by norm_num : ¬(2:ℝ) ≤ 1) (two.trans ((lo 0).trans_eq (div_self pos.ne')))
  have rp (i) : 1 ≤ R i := one_le_pow₀ (by norm_num)
  have Rpos : 0 < (∏ i, R i) := zero_lt_one.trans_le (Finset.one_le_prod₀ fun i _ ↦ rp i)
  have prod : (μ 0)^(r+1)*(∏ i, R i) ≤ H := by
    rw [←Fin.prod_const,←Finset.prod_mul_distrib]
    exact (Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg pos.le (zero_le_one.trans (rp i)))
      (fun i _ ↦ by rw [mul_comm]; exact (le_div_iff₀ pos).mp (lo i))).trans total
  have small : (∏ i, R i) ≤ H :=
    (le_mul_of_one_le_left Rpos.le (one_le_pow₀ unit)).trans prod
  let X := (H / ∏ i, R i)^((↑(r+1:ℕ):ℝ)⁻¹)
  have first : μ 0 ≤ X := by
    apply le_of_pow_le_pow_left₀ (n:=r+1) (by omega) (by dsimp only [X]; positivity)
    dsimp only [X]
    rw [Real.rpow_inv_natCast_pow (by positivity) (by omega)]
    exact (le_div_iff₀ Rpos).mpr prod
  refine ⟨fun i ↦ ⟨k i,level i⟩,by simp [j0],small,?_⟩
  intro i
  have d := (div_lt_iff₀ pos).mp (hi i)
  rw [pow_succ'] at d
  change 2*μ i ≤ 4*X*R i
  change μ i < 2*R i*μ 0 at d
  linarith only [d,mul_le_mul_of_nonneg_right first (zero_le_one.trans (rp i))]

theorem sumProfiles {α : Type*} (r n : ℕ) (S : Set α) (μ : α → Fin (r+1) → ℝ)
    {H C : ℝ} (hH : 1 ≤ H) (hc : 0 ≤ C)
    (minima : ∀ x ∈ S, 1 ≤ μ x 0 ∧ (∀ i, μ x 0 ≤ μ x i) ∧ (∏ i, μ x i) ≤ H)
    (bound : ∀ L : Fin (r+1) → ℝ, 1 ≤ L 0 → (∀ i, L 0 ≤ L i) →
      (∏ i, L i) = 4^(r+1)*H →
      CardBound {x ∈ S | ∀ i, 2*μ x i ≤ L i} (C*(∏ i, L i)^n*L 0^(r+1))) :
    CardBound S (C*(4^(r+1)*H)^(n+1)*2^(r+1)) := by
  obtain ⟨m,large⟩ := pow_unbounded_of_one_lt H (by norm_num : (1:ℝ) < 2)
  let I := Fin (r+1) → Fin m
  let R (j : I) (i : Fin (r+1)) := (2:ℝ)^(j i).val
  let P (j : I) := ∏ i, R j i
  let X (j : I) := (H/P j)^((↑(r+1:ℕ):ℝ)⁻¹)
  let L (j : I) (i : Fin (r+1)) := 4*X j*R j i
  let A (j : I) := {x ∈ S | R j 0 = 1 ∧ P j ≤ H ∧ ∀ i, 2*μ x i ≤ L j i}
  let D := C*(4^(r+1)*H)^(n+1)
  have dp : 0 ≤ D := by dsimp [D]; positivity
  have cover : S ⊆ ⋃ j : I, A j := by
    intro x hx
    obtain ⟨one,order,total⟩ := minima x hx
    obtain ⟨j,lo,hi,good⟩ := ratioProfile hH large (μ x) one order total
    exact Set.mem_iUnion.mpr ⟨j,hx,lo,hi,good⟩
  have each (j : I) : CardBound (A j) (D*(P j)⁻¹) := by
    have unit (i) : 1 ≤ R j i := one_le_pow₀ (by norm_num)
    have pp : 0 < P j := zero_lt_one.trans_le (Finset.one_le_prod₀ fun i _ ↦ unit i)
    rcases (A j).eq_empty_or_nonempty with empty | ⟨x,_,zero,small,_⟩
    · rw [empty]; exact ⟨Set.finite_empty,by simp; positivity⟩
    have xp : 1 ≤ X j := Real.one_le_rpow ((one_le_div pp).mpr small) (by positivity)
    have first : L j 0 = 4*X j := by simp only [L,zero,mul_one]
    have order (i) : L j 0 ≤ L j i := by
      rw [first]; exact le_mul_of_one_le_right (by positivity) (unit i)
    have power : X j^(r+1) = H/P j := Real.rpow_inv_natCast_pow (by positivity) (by omega)
    have prod : (∏ i, L j i) = 4^(r+1)*H := by
      dsimp only [L]
      rw [Finset.prod_mul_distrib,Fin.prod_const,mul_pow,power]
      change 4^(r+1)*(H/P j)*P j = _
      rw [mul_assoc,div_mul_cancel₀ _ pp.ne']
    have cnt := bound (L j) (by rw [first]; linarith) order prod
    refine (cnt.subset (S:=A j) (fun _ h ↦ ⟨h.1,h.2.2.2⟩)).weaken ?_
    rw [prod,first,mul_pow (4:ℝ) (X j),power]
    dsimp only [D]
    rw [pow_succ _ n]
    exact le_of_eq (by ring)
  have fin := Set.finite_iUnion (fun j ↦ (each j).1)
  refine ⟨fin.subset cover,?_⟩
  calc
    _ ≤ ∑ j : I, ((A j).ncard:ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard cover fin).trans (Set.ncard_iUnion_le_of_fintype A)
    _ ≤ ∑ j : I, D*(P j)⁻¹ := Finset.sum_le_sum fun j _ ↦ (each j).2
    _ = D * ∑ j : I, (P j)⁻¹ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (ratioSeries _ _) dp

end DimensionGrowth.SharpBox
