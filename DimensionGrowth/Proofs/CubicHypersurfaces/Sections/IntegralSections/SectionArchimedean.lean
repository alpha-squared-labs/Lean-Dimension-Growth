/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The archimedean product windows of the short-section counts for cubic fivefolds and sixfolds.
For elements of the original integer ring a bound on the norms of all differences suffices for
packing: one rational integer modulus separates the points, for arbitrary centres and ratios of
the radii at the infinite places. -/

public noncomputable section
open Module NumberField Polynomial
namespace DimensionGrowth

theorem integralNormDiameter_count (K : Type) [Field K] [NumberField K]
    (S : Set (𝓞 K)) (D : ℝ)
    (diam : ∀ x ∈ S, ∀ y ∈ S, ((Ideal.span {x-y}).absNorm : ℝ) ≤ D) :
    CardBound S ((2:ℝ)^finrank ℚ K * max 1 D) := by
  let r := finrank ℚ K
  let R := (max 1 D)^((r:ℝ)⁻¹)
  have hR : 1 ≤ R := Real.one_le_rpow (le_max_left ..) (by positivity)
  have size : R^r = max 1 D := Real.rpow_inv_natCast_pow (zero_le_one.trans (le_max_left ..)) finrank_pos.ne'
  let m := ⌊R⌋₊+1
  let I : Ideal (𝓞 K) := Ideal.span {(m : 𝓞 K)}
  have normI : I.absNorm = m^r := by simp only [I, Ideal.absNorm_span_natCast, RingOfIntegers.rank, r]
  have large : D < (I.absNorm : ℝ) := by
    rw [normI, Nat.cast_pow]
    exact ((le_max_right 1 D).trans_eq size.symm).trans_lt
      (pow_lt_pow_left₀ (by simpa [m] using Nat.lt_floor_add_one R)
        (zero_le_one.trans hR) (finrank_pos (R := ℚ) (M := K)).ne')
  let f (x : S) := Ideal.Quotient.mk I x.val
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    by_contra ne
    have mem := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp eq
    have hd := Ideal.absNorm_dvd_absNorm_of_le (I.span_singleton_le_iff_mem.mpr mem)
    have pos := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
      (mt Ideal.span_singleton_eq_bot.mp (sub_ne_zero.mpr ne)))
    exact large.not_ge ((Nat.cast_le.mpr (Nat.le_of_dvd pos hd)).trans (diam _ x.property _ y.property))
  have card := I.absNorm_eq_natCard.symm
  let : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (by rw [card, normI]; exact pow_ne_zero _ (Nat.succ_ne_zero _))
  have finite : Finite S := Finite.of_injective f inj
  have le := Nat.card_le_card_of_injective f inj
  rw [Nat.card_coe_set_eq, card, normI] at le
  refine ⟨Set.toFinite S, (Nat.cast_le.mpr le).trans ?_⟩
  have cap : (m:ℝ) ≤ 2*R := by
    dsimp only [m]
    push_cast
    linarith [Nat.floor_le (zero_le_one.trans hR)]
  rw [Nat.cast_pow, ← size, ← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) cap r

/-- Count an arbitrary translated product of real intervals and complex
disks; the exponent at a complex place is its multiplicity two. -/
theorem integralEmbeddingWindow_count (K : Type) [Field K] [NumberField K]
    (c : InfinitePlace K → ℂ) (R : InfinitePlace K → ℝ) :
    CardBound {x : 𝓞 K | ∀ v : InfinitePlace K, ‖v.embedding (x:K) - c v‖ ≤ R v}
      ((2:ℝ)^finrank ℚ K * max 1 ((2:ℝ)^finrank ℚ K * ∏ v, (R v)^v.mult)) := by
  apply integralNormDiameter_count
  intro x hx y hy
  rw [absNorm_span_eq_abs_fieldNorm, ← InfinitePlace.prod_eq_abs_norm]
  have localBound (v : InfinitePlace K) : v ((x-y : 𝓞 K):K) ≤ 2*R v := by
    rw [← InfinitePlace.norm_embedding_eq]
    change ‖v.embedding ((x:K)-(y:K))‖ ≤ _
    rw [map_sub, show v.embedding (x:K) - v.embedding (y:K) =
      (v.embedding (x:K) - c v) - (v.embedding (y:K) - c v) by abel, two_mul]
    exact (norm_sub_le ..).trans (add_le_add (hx v) (hy v))
  calc
    _ ≤ ∏ v : InfinitePlace K, (2*R v)^v.mult := Finset.prod_le_prod₀
      (fun _ _ ↦ pow_nonneg (apply_nonneg ..) _) (fun v _ ↦ pow_le_pow_left₀ (apply_nonneg ..) (localBound v) _)
    _ = _ := by simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]

private theorem polynomialWindow_root (g : Polynomial ℂ) (deg : 0 < g.natDegree)
    (z : ℂ) (R : ℝ) (hR : 0 ≤ R) (small : ‖g.eval z‖ ≤ ‖g.leadingCoeff‖ * R^g.natDegree) :
    ∃ y ∈ g.roots.toFinset, ‖z-y‖ ≤ R := by
  classical
  have splits := IsAlgClosed.splits g
  have roots : g.roots.toFinset.Nonempty := by
    obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp (splits.natDegree_eq_card_roots ▸ deg)
    exact ⟨y, Multiset.mem_toFinset.mpr hy⟩
  obtain ⟨y, hy, near⟩ := g.roots.toFinset.exists_min_image (fun t ↦ ‖z-t‖) roots
  have product (s : Multiset ℂ) (low : ∀ t ∈ s, ‖z-y‖ ≤ ‖z-t‖) :
      ‖z-y‖^s.card ≤ ‖(s.map (z-·)).prod‖ := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons t s ih =>
      rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_mul (low t (Multiset.mem_cons_self ..))
        (ih (fun u hu ↦ low u (Multiset.mem_cons_of_mem hu))) (by positivity) (norm_nonneg _)
  have lead : 0 < ‖g.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr
    (fun eq ↦ by simp [eq] at deg))
  rw [splits.eval_eq_prod_roots, norm_mul] at small
  refine ⟨y, hy, le_of_pow_le_pow_left₀ deg.ne' hR ?_⟩
  calc
    _ = ‖z-y‖^g.roots.card := by rw [splits.natDegree_eq_card_roots]
    _ ≤ _ := (product g.roots (fun t ht ↦ near t (Multiset.mem_toFinset.mpr ht))).trans
      ((mul_le_mul_iff_right₀ lead).mp small)

/-- Simultaneous sublevel bounds for a section polynomial along one
original integral coordinate, with no dependence on its coefficients. -/
theorem polynomialEmbeddingWindow_count (K : Type) [Field K] [NumberField K]
    (g : Polynomial K) (deg : 0 < g.natDegree) (R : InfinitePlace K → ℝ) (hR : ∀ v, 0 ≤ R v) :
    CardBound {x : 𝓞 K | ∀ v : InfinitePlace K, v (g.eval (x:K)) ≤ v g.leadingCoeff * (R v)^g.natDegree}
      ((g.natDegree:ℝ)^(Fintype.card (InfinitePlace K)) *
        ((2:ℝ)^finrank ℚ K * max 1 ((2:ℝ)^finrank ℚ K * ∏ v, (R v)^v.mult))) := by
  classical
  let poly (v : InfinitePlace K) := g.map v.embedding
  let roots (v : InfinitePlace K) := (poly v).roots.toFinset
  let T := (v : InfinitePlace K) → ↥(roots v)
  let window (c : T) := {x : 𝓞 K | ∀ v, ‖v.embedding (x:K) - (c v).val‖ ≤ R v}
  let S := {x : 𝓞 K | ∀ v : InfinitePlace K, v (g.eval (x:K)) ≤ v g.leadingCoeff * (R v)^g.natDegree}
  have count := cardBound_of_finite_cover S window (fun (x : 𝓞 K) hx ↦ by
    have chooseRoot (v : InfinitePlace K) : ∃ y ∈ roots v, ‖v.embedding (x:K)-y‖ ≤ R v := by
      apply polynomialWindow_root (poly v) (by simpa [poly] using deg) _ _ (hR v)
      simpa [poly, Polynomial.eval_map_apply, InfinitePlace.norm_embedding_eq] using hx v
    choose c mem bound using chooseRoot
    exact ⟨fun v ↦ ⟨c v,mem v⟩, bound⟩)
    (fun c ↦ integralEmbeddingWindow_count K (fun v ↦ (c v).val) R)
  have card : Fintype.card T ≤ g.natDegree^(Fintype.card (InfinitePlace K)) := by
    rw [Fintype.card_pi]
    simpa only [Finset.prod_const, Finset.card_univ] using Finset.prod_le_prod
      (s := (Finset.univ : Finset (InfinitePlace K))) (f := fun v ↦ Fintype.card ↥(roots v))
      (g := fun _ ↦ g.natDegree) (fun v _ ↦ by
        rw [Fintype.card_coe]
        exact (Multiset.toFinset_card_le _).trans (by simpa [poly] using (poly v).card_roots'))
  exact count.weaken (mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity))

end DimensionGrowth
