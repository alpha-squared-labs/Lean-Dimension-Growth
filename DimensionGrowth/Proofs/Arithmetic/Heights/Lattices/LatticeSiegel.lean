/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.LineCount
public import TauCeti.NumberTheory.Height.Arakelov.Basic
import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Hom.PowersetCard

/-! From a basis of small projective height to relative box minima.
The field is fixed and the basis may depend on the subspace. -/

public noncomputable section
open NumberField Module
open scoped BigOperators

namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

/-- Sorting the widths of a full independent family bounds each successive
minimum by the corresponding ordered width. This includes the empty family. -/
theorem minimaProduct_le_boxProduct (U : Submodule K (Vec K n))
    (z : Fin (finrank K U) → Vec K n) (hz : LinearIndependent K z)
    (T : Fin (finrank K U) → ℝ) (hT : ∀ i, 0 ≤ T i)
    (hzT : ∀ i, z i ∈ (U : Set _) ∩ integralBox K n (T i)) :
    (∏ i : Fin (finrank K U), relMinimum U (i.val + 1)) ≤ ∏ i, T i := by
  classical
  let σ := Tuple.sort T
  have ordered : Monotone (T ∘ σ) := Tuple.monotone_sort T
  have bound (j : Fin (finrank K U)) : relMinimum U (j.val + 1) ≤ T (σ j) := by
    let e := Fin.castLE j.isLt
    let w (i : Fin (j.val + 1)) := z (σ (e i))
    have independent : LinearIndependent K w :=
      hz.comp (σ ∘ e) (σ.injective.comp (Fin.castLE_injective j.isLt))
    have le : Submodule.span K (Set.range w) ≤ integralBoxSpan U (T (σ j)) := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      obtain ⟨mem, integral, size⟩ := hzT (σ (e i))
      exact ⟨mem, integral, fun k v ↦ (size k v).trans
        (ordered (show e i ≤ j from Nat.le_of_lt_succ i.isLt))⟩
    apply relMinimum_le_of_rank U (hT _)
    simpa only [finrank_span_eq_card independent, Fintype.card_fin] using Submodule.finrank_mono le
  exact (Finset.prod_le_prod₀ (fun i _ ↦ zero_le_one.trans (relMinimum_one_le U (by omega) i.isLt))
    (fun j _ ↦ bound j)).trans_eq (Equiv.prod_comp σ T)

/-- The balancing constant also applies directly to any nonzero coordinate tuple. -/
theorem balancedIntegralTuple (K : Type) [Field K] [NumberField K] :
    ∃ c ≥ (1 : ℝ), ∀ (n : ℕ) (z : Vec K n), z ≠ 0 →
      ∃ s : Kˣ, s • z ∈ integralBox K n (c * Height.mulHeight z) := by
  obtain ⟨a, _, balance⟩ := balancedRepresentative K
  refine ⟨max 1 a, le_max_left .., ?_⟩
  intro n z hz
  let P := Projectivization.mk K z hz
  obtain ⟨b, hb, box⟩ := balance n P
  obtain ⟨t, ht⟩ := Projectivization.exists_smul_eq_mk_rep K z hz
  refine ⟨Units.mk0 b hb * t, ?_⟩
  rw [mul_smul, ht]
  refine ⟨box.1, fun i v ↦ (box.2 i v).trans ?_⟩
  rw [show P.mulHeight = Height.mulHeight z from Projectivization.mulHeight_mk _]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (Height.mulHeight_pos _).le

/-- Balancing the projective points of a basis independently retains their
linear independence. The balancing constant only depends on the base field. -/
theorem minimaProduct_le_basisHeights (K : Type) [Field K] [NumberField K] :
    ∃ c ≥ (1 : ℝ), ∀ (n : ℕ) (U : Submodule K (Vec K n))
      (z : Fin (finrank K U) → Vec K n), LinearIndependent K z → (∀ i, z i ∈ U) →
      (∏ i : Fin (finrank K U), relMinimum U (i.val + 1)) ≤
        c ^ finrank K U * ∏ i, Height.mulHeight (z i) := by
  classical
  obtain ⟨c, hc, balance⟩ := balancedIntegralTuple K
  refine ⟨c, hc, ?_⟩
  intro n U z independent mem
  choose s box using fun i ↦ balance n (z i) (independent.ne_zero i)
  let y i := s i • z i
  have member (i) : y i ∈ (U : Set _) ∩ integralBox K n (c * Height.mulHeight (z i)) :=
    ⟨U.smul_mem (s i : K) (mem i), box i⟩
  have prod := minimaProduct_le_boxProduct U y (independent.units_smul s)
    (fun i ↦ c * Height.mulHeight (z i))
    (fun i ↦ mul_nonneg (zero_le_one.trans hc) (Height.mulHeight_pos _).le) member
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using prod

/-- The increasing maximal minors used for the Euclidean Plücker height. -/
def orderedPlaneMinors (U : Submodule K (Vec K n))
    (s : Set.powersetCard (Fin n) (finrank K U)) : K :=
  (Matrix.of fun i j ↦ (Module.finBasis K U i : Vec K n)
    (Set.powersetCard.ofFinEmbEquiv.symm s j)).det

/-- At finite places the tuple heights use the same maximum. Only the
archimedean comparison contributes the square root of the number of coordinates. -/
private theorem height2_pow_le_sup {ι : Type*} [Finite ι] (y : ι → K) :
    TauCeti.height2 y ^ finrank ℚ K ≤
      (√(Nat.card ι) ^ finrank ℚ K) * Height.mulHeight y := by
  classical
  let := Fintype.ofFinite ι
  by_cases hy : y = 0
  · rw [hy, TauCeti.height2_zero, zero_pow (finrank_pos (R := ℚ) (M := K)).ne',
      Height.mulHeight_zero, mul_one]
    positivity
  let M (v : InfinitePlace K) := ⨆ i, v (y i)
  have hM (v : InfinitePlace K) : 0 ≤ M v := Real.iSup_nonneg_of_nonnegHomClass v _
  have localBound (v : InfinitePlace K) :
      (∑ i, ‖v.embedding (y i)‖ ^ 2) ^ ((v.mult : ℝ) / 2) ≤
        (√(Nat.card ι) * M v) ^ v.mult := by
    let S := ∑ i, ‖v.embedding (y i)‖ ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have bound : S ≤ (Nat.card ι : ℝ) * M v ^ 2 := calc
      S ≤ ∑ _i : ι, M v ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [InfinitePlace.norm_embedding_eq]
        have hi : v (y i) ≤ M v := Finite.le_ciSup_of_le i le_rfl
        exact pow_le_pow_left₀ (apply_nonneg v (y i)) hi 2
      _ = _ := by simp [Nat.card_eq_fintype_card]
    have root := Real.sqrt_le_sqrt bound
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (hM v)] at root
    have eq : S ^ ((v.mult : ℝ) / 2) = (√S) ^ v.mult := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hS]
      congr 1
      ring
    exact eq.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) root _)
  rw [← TauCeti.arakelovMulHeight_of_ne_zero hy, TauCeti.arakelovMulHeight_eq hy,
    NumberField.mulHeight_eq hy, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
  calc
    _ ≤ ∏ v : InfinitePlace K, (√(Nat.card ι) * M v) ^ v.mult :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun v _ ↦ localBound v)
    _ = _ := by simp_rw [mul_pow]; rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
                  InfinitePlace.sum_mult_eq]

/-- The degree power of the absolute Euclidean Plücker height is bounded
by the project's relative height, with an explicit factor uniform in U. -/
theorem euclideanPluckerHeight_pow_le (U : Submodule K (Vec K n)) :
    TauCeti.height2 (orderedPlaneMinors U) ^ finrank ℚ K ≤
      √(n.choose (finrank K U) : ℝ) ^ finrank ℚ K * planeHeight U := by
  let full (c : Fin (finrank K U) → Fin n) :=
    (Matrix.of fun i j ↦ (Module.finBasis K U i : Vec K n) (c j)).det
  let cols (s : Set.powersetCard (Fin n) (finrank K U)) (j : Fin (finrank K U)) :=
    Set.powersetCard.ofFinEmbEquiv.symm s j
  have sup : Height.mulHeight (orderedPlaneMinors U) ≤ planeHeight U :=
    Height.mulHeight_comp_le cols full
  have h := height2_pow_le_sup (orderedPlaneMinors U)
  rw [Set.powersetCard.card, Nat.card_fin] at h
  exact h.trans (mul_le_mul_of_nonneg_left sup (by positivity))

/-- A basis satisfying the absolute Siegel bound gives the reverse
inequality for the original integral box. Its height constant A is raised
to the field degree. -/
theorem minimaProduct_le_of_absolute_basis (K : Type) [Field K] [NumberField K] :
    ∃ c ≥ (1 : ℝ), ∀ (n : ℕ) (U : Submodule K (Vec K n)) (A : ℝ), 0 ≤ A →
      ∀ z : Fin (finrank K U) → Vec K n, LinearIndependent K z → (∀ i, z i ∈ U) →
        (∏ i, Height.mulHeight (z i) ^ ((finrank ℚ K : ℝ)⁻¹)) ≤
          A * TauCeti.height2 (orderedPlaneMinors U) →
        (∏ i : Fin (finrank K U), relMinimum U (i.val + 1)) ≤
          (c ^ finrank K U * A ^ finrank ℚ K *
            √(n.choose (finrank K U) : ℝ) ^ finrank ℚ K) * planeHeight U := by
  classical
  obtain ⟨c, hc, balance⟩ := minimaProduct_le_basisHeights K
  refine ⟨c, hc, ?_⟩
  intro n U A hA z hi hmem hprod
  let d := finrank ℚ K
  let r := finrank K U
  have rel : (∏ i, Height.mulHeight (z i)) ≤
      A ^ d * TauCeti.height2 (orderedPlaneMinors U) ^ d := by
    have h := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦
      Real.rpow_nonneg (Height.mulHeight_pos (z i)).le _) hprod d
    simpa only [← Finset.prod_pow, Real.rpow_inv_natCast_pow (Height.mulHeight_pos _).le
      (finrank_pos (R := ℚ) (M := K)).ne', mul_pow, d] using h
  calc
    _ ≤ c ^ r * ∏ i, Height.mulHeight (z i) := balance n U z hi hmem
    _ ≤ c ^ r * (A ^ d * (√(n.choose r : ℝ) ^ d * planeHeight U)) :=
      mul_le_mul_of_nonneg_left (rel.trans (mul_le_mul_of_nonneg_left (euclideanPluckerHeight_pow_le U)
        (pow_nonneg hA _))) (pow_nonneg (zero_le_one.trans hc) _)
    _ = _ := by change _ = (c ^ r * A ^ d * √(n.choose r : ℝ) ^ d) * planeHeight U; ring

end DimensionGrowth
