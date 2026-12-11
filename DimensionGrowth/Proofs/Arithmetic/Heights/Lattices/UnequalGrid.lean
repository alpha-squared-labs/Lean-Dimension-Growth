/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedEquations
import Mathlib.Data.Set.Card.Arithmetic

/-! The unequal coordinate grid used to count Grassmannian frames.
Split each coordinate set into pieces of a common scale and apply the
uniform constructible-set bound inside each product of pieces. -/

public noncomputable section
open scoped BigOperators

namespace DimensionGrowth

private theorem finset_parts {α : Type*} (G : Finset α) {m L : ℕ} (capacity : G.card ≤ m * L) :
    ∃ part : Fin m → Finset α, (∀ j, (part j).card ≤ L) ∧
      ∀ x ∈ G, ∃ j, x ∈ part j := by
  classical
  let label (x : G) : Fin m × Fin L := finProdFinEquiv.symm (Fin.castLE capacity (G.equivFin x))
  have inj : Function.Injective label :=
    finProdFinEquiv.symm.injective.comp ((Fin.castLE_injective capacity).comp G.equivFin.injective)
  let fibre (j : Fin m) := Finset.univ.filter fun x : G ↦ (label x).1 = j
  refine ⟨fun j ↦ (fibre j).map (Function.Embedding.subtype _), fun j ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Finset.card_map]
    calc
      _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card_of_injOn
        (fun x : G ↦ (label x).2) (fun _ _ ↦ Finset.mem_univ _) (fun x hx y hy eq ↦
          inj (Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) eq))
      _ = L := by simp
  · let y : G := ⟨x, hx⟩
    exact ⟨(label y).1, Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩

/-- The cost of the equal-sided grid estimate times the number of
product boxes needed to cover the actual coordinate sets. -/
private theorem constructibleGrid_parts (b n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (k : Type) [Field k] [IsAlgClosed k] (S : Set (Vec k n))
      (G : Fin n → Finset k) (e L : ℕ) (m : Fin n → ℕ), 1 ≤ L →
      complexity S b → dimAtMost S e → (∀ i, (G i).card ≤ m i * L) →
      CardBound (S ∩ gridSet G) (C * L ^ e * ∏ i, (m i : ℝ)) := by
  classical
  obtain ⟨C, bound⟩ := constructibleGrid_bound b n
  refine ⟨max C 1, le_max_right .., ?_⟩
  intro k _ _ S G e L m hL hb he hm
  choose part size cover using fun i ↦ finset_parts (G i) (hm i)
  let P := (i : Fin n) → Fin (m i)
  let cell (j : P) := S ∩ gridSet (fun i ↦ part i (j i))
  have hc (j : P) : CardBound (cell j) (C * L ^ e) :=
    bound k S _ e L hL hb he (fun i ↦ size i (j i))
  have subset : S ∩ gridSet G ⊆ ⋃ j, cell j := by
    intro x hx
    choose j hj using fun i ↦ cover i (x i) (hx.2 i)
    exact Set.mem_iUnion.mpr ⟨j, hx.1, hj⟩
  have finite := Set.finite_iUnion (fun j ↦ (hc j).1)
  refine ⟨finite.subset subset, ?_⟩
  calc
    _ ≤ ((∑ j : P, (cell j).ncard : ℕ) : ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard subset finite).trans (Set.ncard_iUnion_le_of_fintype cell)
    _ = ∑ j : P, ((cell j).ncard : ℝ) := Nat.cast_sum ..
    _ ≤ ∑ _j : P, max C 1 * L ^ e := Finset.sum_le_sum fun j _ ↦
      (hc j).2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    _ = _ := by simp [P, Fintype.card_pi, mul_comm]

/-- At any relative scale J ≥ 1, a bounded-complexity set of dimension
at most e contributes O(J^e ∏ max(1,Wᵢ/J)). Each Wᵢ bounds the
cardinality of its own coordinate set. The constant depends only on
complexity and ambient dimension. -/
theorem constructibleGrid_at_scale (b n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (k : Type) [Field k] [IsAlgClosed k] (S : Set (Vec k n))
      (G : Fin n → Finset k) (e : ℕ) (J : ℝ) (W : Fin n → ℝ), e ≤ n → 1 ≤ J →
      complexity S b → dimAtMost S e → (∀ i, ((G i).card : ℝ) ≤ W i) →
      CardBound (S ∩ gridSet G) (C * J ^ e * ∏ i, max 1 (W i / J)) := by
  classical
  obtain ⟨C, hC, bound⟩ := constructibleGrid_parts b n
  let A := (2 : ℝ) ^ n
  have hA : 1 ≤ A := one_le_pow₀ (by norm_num)
  refine ⟨C * A * A, one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hA) hA, ?_⟩
  intro k _ _ S G e J W hn hJ hb he sizes
  let L := ⌈J⌉₊
  let m (i : Fin n) := ⌈W i / J⌉₊
  have pos : 0 < J := zero_lt_one.trans_le hJ
  have hW (i) : 0 ≤ W i := (Nat.cast_nonneg _).trans (sizes i)
  have cover (i) : (G i).card ≤ m i * L := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    calc
      _ ≤ W i / J * J := (sizes i).trans_eq (div_mul_cancel₀ _ pos.ne').symm
      _ ≤ _ := mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) pos.le (Nat.cast_nonneg _)
  have small (i) : (m i : ℝ) ≤ 2 * max 1 (W i / J) := by
    have h := (Nat.ceil_lt_add_one (div_nonneg (hW i) pos.le)).le
    linarith [le_max_left 1 (W i / J), le_max_right 1 (W i / J)]
  have scale : (L : ℝ) ^ e ≤ A * J ^ e := calc
    _ ≤ (2 * J) ^ e := pow_le_pow_left₀ (Nat.cast_nonneg _)
      ((Nat.ceil_lt_add_one pos.le).le.trans (by linarith)) _
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn) (pow_nonneg pos.le _)
  have count := bound k S G e L m (Nat.one_le_ceil_iff.mpr pos) hb he cover
  refine ⟨count.1, count.2.trans ?_⟩
  calc
    _ ≤ (C * (A * J ^ e)) * ∏ i, (2 * max 1 (W i / J)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left scale (zero_le_one.trans hC))
        (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦ small i))
        (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        (mul_nonneg (zero_le_one.trans hC) (mul_nonneg (zero_le_one.trans hA) (pow_nonneg pos.le _)))
    _ = _ := by rw [Finset.prod_mul_distrib, Fin.prod_const]; dsimp only [A]; ring

/-- With a cut between the e largest capacities and the remaining
ones, only the product of those e capacities enters the bound. -/
theorem constructibleGrid_largestSides (b n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (k : Type) [Field k] [IsAlgClosed k] (S : Set (Vec k n))
      (G : Fin n → Finset k) (I : Finset (Fin n)) (J : ℝ) (W : Fin n → ℝ),
      1 ≤ J → complexity S b → dimAtMost S I.card → (∀ i, ((G i).card : ℝ) ≤ W i) →
      (∀ i ∈ I, J ≤ W i) → (∀ i ∉ I, W i ≤ J) →
      CardBound (S ∩ gridSet G) (C * ∏ i ∈ I, W i) := by
  obtain ⟨C, hC, bound⟩ := constructibleGrid_at_scale b n
  refine ⟨C, hC, ?_⟩
  intro k _ _ S G I J W hJ hb he sizes large small
  have pos := zero_lt_one.trans_le hJ
  have h := bound k S G I.card J W (by simpa using I.card_le_univ) hJ hb he sizes
  have prod : (∏ i, max 1 (W i / J)) = ∏ i ∈ I, W i / J := by
    calc
      _ = ∏ i ∈ I, max 1 (W i / J) := (Finset.prod_subset (Finset.subset_univ I)
        (fun i _ hi ↦ max_eq_left ((div_le_one pos).mpr (small i hi)))).symm
      _ = _ := Finset.prod_congr rfl (fun i hi ↦ max_eq_right ((one_le_div pos).mpr (large i hi)))
  rwa [prod, Finset.prod_div_distrib, Finset.prod_const, mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero _ pos.ne')] at h

/-- If every coordinate has capacity at least J, codimension c saves
J^c against the product of all the capacities. -/
theorem constructibleGrid_minSide (b n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (k : Type) [Field k] [IsAlgClosed k] (S : Set (Vec k n))
      (G : Fin n → Finset k) (e c : ℕ) (J : ℝ) (W : Fin n → ℝ), e + c = n →
      1 ≤ J → complexity S b → dimAtMost S e →
      (∀ i, ((G i).card : ℝ) ≤ W i) → (∀ i, J ≤ W i) →
      CardBound (S ∩ gridSet G) (C * (∏ i, W i) / J ^ c) := by
  obtain ⟨C, hC, bound⟩ := constructibleGrid_at_scale b n
  refine ⟨C, hC, ?_⟩
  intro k _ _ S G e c J W dim hJ hb he sizes large
  have pos := zero_lt_one.trans_le hJ
  have h := bound k S G e J W (by omega) hJ hb he sizes
  have eq (i) : max 1 (W i / J) = W i / J := max_eq_right ((one_le_div pos).mpr (large i))
  rw [show C * J ^ e * ∏ i, max 1 (W i / J) = C * (∏ i, W i) / J ^ c by
    simp_rw [eq, Finset.prod_div_distrib, Fin.prod_const, ← dim, pow_add]
    field_simp] at h
  exact h

end DimensionGrowth
