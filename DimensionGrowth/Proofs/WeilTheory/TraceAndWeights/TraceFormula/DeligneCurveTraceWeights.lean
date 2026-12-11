/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneAffinePointCount
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeightsFromTraceGrowth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Multiset.Fintype

/-! Deligne, Weil II, Lemma 1.8.1 and Remark 1.8.2, p. 175.
On extensions splitting all punctures the logarithmic derivative of (1.8.1.1)
puts the boundary roots and the degree-one roots on the same side. -/

@[expose] public noncomputable section
open Filter Asymptotics
open scoped BigOperators
namespace DimensionGrowth.Deligne

/-- The pointwise trace estimate and the number of rational points give the
growth rate of the interior term in (1.8.1.1) at each extension degree. -/
theorem openTraceSum_bound {Y : Type*} [Fintype Y] (t : Y → ℂ)
    {b q C r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (n : ℕ)
    (count : (Fintype.card Y : ℝ) ≤ C * q ^ n) (pointwise : ∀ y, ‖t y‖ ≤ r * b ^ n) :
    ‖∑ y, t y‖ ≤ (C * r) * (q * b) ^ n := by
  calc
    _ ≤ ∑ y, ‖t y‖ := norm_sum_le _ _
    _ ≤ ∑ _y : Y, r * b ^ n := Finset.sum_le_sum fun y _ ↦ pointwise y
    _ = (Fintype.card Y : ℝ) * (r * b ^ n) := by simp
    _ ≤ (C * q ^ n) * (r * b ^ n) := mul_le_mul_of_nonneg_right count (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- The local roots have absolute value at most B raised to the residue
degree whenever the interior trace sums grow as B to the extension degree
and the degree-two roots have absolute value at most B. The same bound B
holds for degree one. Multiplicities are retained at every puncture. -/
theorem boundary_and_degreeOne_norm_of_trace
    {Y A T : Type*} [Fintype Y] [Fintype A] [Fintype T]
    {I : Y → Type*} [∀ y, Fintype (I y)]
    (d : Y → ℕ) (pos : ∀ y, 0 < d y) (localRoot : ∀ y, I y → ℂ)
    (one : A → ℂ) (two : T → ℂ) {B : ℝ} (nonneg : 0 ≤ B)
    (top : ∀ t, ‖two t‖ ≤ B) (openSum : ℕ → ℂ)
    (growth : ∃ C : ℝ, ∀ n, 0 < n → ‖openSum n‖ ≤ C * B ^ n)
    (trace : ∀ n, 0 < n → (∀ y, d y ∣ n) →
      openSum n + ∑ y, (d y : ℂ) * ∑ i, localRoot y i ^ (n / d y) =
        (∑ t, two t ^ n) - ∑ a, one a ^ n) :
    (∀ y i, ‖localRoot y i‖ ≤ B ^ d y) ∧ ∀ a, ‖one a‖ ≤ B := by
  classical
  let m := ∏ y, d y
  have hm : 0 < m := Finset.prod_pos fun y _ ↦ pos y
  have divides (y : Y) : d y ∣ m := Finset.dvd_prod_of_mem d (Finset.mem_univ y)
  let J := (y : Y) × (Fin (d y) × I y)
  let a : A ⊕ J → ℂ := Sum.elim (fun x ↦ one x ^ m)
    (fun x ↦ localRoot x.1 x.2.2 ^ (m / d x.1))
  let b : T → ℂ := fun t ↦ two t ^ m
  have powSum (n : ℕ) : ∑ x, a x ^ n =
      (∑ x, one x ^ (m*n)) + ∑ y, (d y : ℂ) * ∑ i, localRoot y i ^ ((m*n) / d y) := by
    rw [Fintype.sum_sum_type]
    congr 1
    · simp [a, pow_mul]
    · change (∑ x : (y : Y) × (Fin (d y) × I y), (localRoot x.1 x.2.2 ^ (m / d x.1)) ^ n) = _
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro y _
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have div : (m*n) / d y = (m / d y)*n := by
        rw [Nat.mul_comm m n, Nat.mul_div_assoc _ (divides y), Nat.mul_comm]
      simp only [div, pow_mul]
  obtain ⟨C,hC⟩ := growth
  have est : (fun n : ℕ ↦ ∑ x, a x ^ n - ∑ t, b t ^ n) =O[atTop] fun n ↦ (B ^ m) ^ n := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h := trace (m*n) (Nat.mul_pos hm hn) (fun y ↦ dvd_mul_of_dvd_left (divides y) n)
    have eq : (∑ x, a x ^ n) - ∑ t, b t ^ n = -openSum (m*n) := by
      rw [powSum]
      simp only [b, ← pow_mul]
      linear_combination h
    simpa only [eq, norm_neg, Real.norm_eq_abs, ← pow_mul, abs_of_nonneg (pow_nonneg nonneg _)] using (hC (m*n) (Nat.mul_pos hm hn))
  have bound := Stacks.EtaleCohomology.norm_le_of_isBigO_sum_pow_sub_sum_pow
    (pow_nonneg nonneg m) (fun t ↦ (norm_pow (two t) m).trans_le (pow_le_pow_left₀ (norm_nonneg _) (top t) _)) est
  constructor
  · intro y i
    have h := bound (Sum.inr ⟨y,⟨⟨0,pos y⟩,i⟩⟩)
    change ‖localRoot y i ^ (m / d y)‖ ≤ B ^ m at h
    have rad : (B ^ d y) ^ (m / d y) = B ^ m := by rw [← pow_mul, Nat.mul_div_cancel' (divides y)]
    rw [norm_pow, ← rad] at h
    exact le_of_pow_le_pow_left₀ (Nat.div_pos (Nat.le_of_dvd hm (divides y)) (pos y)).ne' (by positivity) h
  · intro i
    have h := bound (Sum.inl i)
    change ‖one i ^ m‖ ≤ B ^ m at h
    rw [norm_pow] at h
    exact le_of_pow_le_pow_left₀ hm.ne' nonneg h

/-- Weil II (1.8.1.2) and (1.8.2) from the trace identity of the extended
sheaf, the pointwise estimate on U, and the upper bound for degree two.
The local bound uses the cardinality q^d of each puncture's own residue field. -/
theorem weakBoundaryWeight_of_curveTrace
    {Y A T : Type*} [Fintype Y] [Fintype A] [Fintype T] {I : Y → Type*} [∀ y, Fintype (I y)]
    (d : Y → ℕ) (pos : ∀ y, 0 < d y) (localRoot : ∀ y, I y → ℂ)
    (one : A → ℂ) (two : T → ℂ) {q : ℝ} (hq : 0 < q) (w : ℤ)
    (top : ∀ t, ‖two t‖ ≤ q ^ (((w : ℝ)+2)/2))
    (U : ℕ → Type*) [∀ n, Fintype (U n)] (pointTrace : ∀ n, U n → ℂ)
    {C r : ℝ} (rank : 0 ≤ r)
    (count : ∀ n, 0 < n → (Fintype.card (U n) : ℝ) ≤ C * q ^ n)
    (pointwise : ∀ n, 0 < n → ∀ x, ‖pointTrace n x‖ ≤ r * (q ^ ((w : ℝ)/2)) ^ n)
    (trace : ∀ n, 0 < n → (∀ y, d y ∣ n) →
      (∑ x, pointTrace n x) + ∑ y, (d y : ℂ) * ∑ i, localRoot y i ^ (n / d y) =
        (∑ t, two t ^ n) - ∑ a, one a ^ n) :
    (∀ y i, ‖localRoot y i‖ ≤ (q ^ d y) ^ (((w : ℝ)+2)/2)) ∧
      ∀ a, ‖one a‖ ≤ q ^ (((w : ℝ)+2)/2) := by
  let b := q ^ ((w : ℝ)/2)
  have rad : q * b = q ^ (((w : ℝ)+2)/2) := by
    rw [show ((w : ℝ)+2)/2 = 1 + (w : ℝ)/2 by ring, Real.rpow_add hq, Real.rpow_one]
  have bounds := boundary_and_degreeOne_norm_of_trace d pos localRoot one two
    (Real.rpow_nonneg hq.le _) top (fun n ↦ ∑ x, pointTrace n x)
    ⟨C*r, fun n hn ↦ by rw [← rad]; exact openTraceSum_bound _ (Real.rpow_nonneg hq.le _) rank n (count n hn) (pointwise n hn)⟩ trace
  refine ⟨fun y i ↦ ?_, bounds.2⟩
  simpa only [Real.rpow_pow_comm hq.le] using bounds.1 y i

private theorem tracePowers_as_rootSum {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (ι : E →+* ℂ) (f : Module.End E V) (n : ℕ) :
    ι (LinearMap.trace E V (f ^ n)) = ∑ z : (f.charpoly.map ι).roots, (z : ℂ) ^ n := by
  classical
  rw [Stacks.EtaleCohomology.map_trace_pow_eq_sum_roots_map_pow, Finset.sum_eq_multiset_sum]
  exact (congrArg Multiset.sum (Multiset.map_univ _ (fun z : ℂ ↦ z ^ n))).symm

/-- Pointwise purity bounds the trace on the stalk by its rank times the
common upper bound for the moduli of the Frobenius eigenvalues. -/
theorem norm_trace_of_root_bound {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (ι : E →+* ℂ) (f : Module.End E V) {b : ℝ}
    (h : ∀ z ∈ (f.charpoly.map ι).roots, ‖z‖ ≤ b) :
    ‖ι (LinearMap.trace E V f)‖ ≤ (Module.finrank E V : ℝ) * b := by
  classical
  let P := f.charpoly.map ι
  have card : Fintype.card P.roots = Module.finrank E V := by
    rw [Multiset.card_coe]
    exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm.trans
      ((Polynomial.natDegree_map_eq_of_injective ι.injective f.charpoly).trans f.charpoly_natDegree)
  have trace := tracePowers_as_rootSum ι f 1
  simp only [pow_one] at trace
  calc
    _ = ‖∑ z : P.roots, (z : ℂ)‖ := congrArg norm trace
    _ ≤ ∑ z : P.roots, ‖(z : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : P.roots, b := Finset.sum_le_sum fun z _ ↦ h z Multiset.coe_mem
    _ = _ := by simp [card]

/-- Apply (1.8.1.2) to finite-dimensional Frobenius operators over a
coefficient field with a chosen complex embedding. The identity needed
from geometry is the signed trace formula for their actual powers. -/
theorem weakBoundaryFrobenius_of_curveTrace {E : Type*} [Field E] (ι : E →+* ℂ)
    {Y : Type*} [Fintype Y] (d : Y → ℕ) (pos : ∀ y, 0 < d y)
    {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module E (V y)] [∀ y, FiniteDimensional E (V y)]
    (localFrob : ∀ y, Module.End E (V y))
    {H₁ H₂ : Type*} [AddCommGroup H₁] [Module E H₁] [FiniteDimensional E H₁]
    [AddCommGroup H₂] [Module E H₂] [FiniteDimensional E H₂]
    (F₁ : Module.End E H₁) (F₂ : Module.End E H₂) {q : ℝ} (hq : 0 < q) (w : ℤ)
    (top : ∀ z ∈ (F₂.charpoly.map ι).roots, ‖z‖ ≤ q ^ (((w : ℝ)+2)/2))
    (U : ℕ → Type*) [∀ n, Fintype (U n)] (pointTrace : ∀ n, U n → E)
    {C r : ℝ} (rank : 0 ≤ r) (count : ∀ n, 0 < n → (Fintype.card (U n) : ℝ) ≤ C * q ^ n)
    (pointwise : ∀ n, 0 < n → ∀ x, ‖ι (pointTrace n x)‖ ≤ r * (q ^ ((w : ℝ)/2)) ^ n)
    (trace : ∀ n, 0 < n → (∀ y, d y ∣ n) →
      (∑ x, pointTrace n x) + ∑ y, (d y : E) * LinearMap.trace E (V y) (localFrob y ^ (n/d y)) =
        LinearMap.trace E H₂ (F₂ ^ n) - LinearMap.trace E H₁ (F₁ ^ n)) :
    (∀ y, ∀ z ∈ ((localFrob y).charpoly.map ι).roots, ‖z‖ ≤ (q ^ d y) ^ (((w : ℝ)+2)/2)) ∧
      ∀ z ∈ (F₁.charpoly.map ι).roots, ‖z‖ ≤ q ^ (((w : ℝ)+2)/2) := by
  classical
  let L (y) := ((localFrob y).charpoly.map ι).roots
  let one := (F₁.charpoly.map ι).roots
  let two := (F₂.charpoly.map ι).roots
  obtain ⟨atBoundary, inOne⟩ := weakBoundaryWeight_of_curveTrace d pos
    (fun (y : Y) (i : L y) ↦ (i : ℂ)) (fun a : one ↦ (a : ℂ)) (fun t : two ↦ (t : ℂ))
    hq w (fun t ↦ top t Multiset.coe_mem) U (fun n x ↦ ι (pointTrace n x)) rank count pointwise
    (fun n hn split ↦ by
      simpa only [map_add, map_sum, map_mul, map_natCast, map_sub, tracePowers_as_rootSum] using
        congrArg ι (trace n hn split))
  exact ⟨fun y z hz ↦ atBoundary y ((L y).mkToType z ⟨0, Multiset.count_pos.mpr hz⟩),
    fun z hz ↦ inOne (one.mkToType z ⟨0, Multiset.count_pos.mpr hz⟩)⟩

open AlgebraicGeometry CategoryTheory

/-- The weak local weight bound of (1.8.1.2) on a punctured affine curve.
The interior terms are actual Frobenius traces at the points over each
extension field. The rank bound and the pointwise eigenvalue bound suffice
for the growth estimate on the open Euler factor. -/
theorem weakBoundaryFrobenius_of_affineCurveTrace {K A E : Type} [Field K] [Fintype K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (dim : ringKrullDim A ≤ 1)
    {U : Scheme.{0}} (j : U ⟶ Spec (.of A)) [Mono j] (L : ℕ → Type)
    [∀ n, Field (L n)] [∀ n, Fintype (L n)] [∀ n, Algebra K (L n)]
    (degree : ∀ n, 0 < n → Module.finrank K (L n) = n)
    [∀ n, Fintype (affineSubschemePoints (K := K) j (L n))]
    [Field E] (ι : E →+* ℂ) (w : ℤ)
    {S : ∀ n, affineSubschemePoints (K := K) j (L n) → Type*}
    [∀ n x, AddCommGroup (S n x)] [∀ n x, Module E (S n x)] [∀ n x, FiniteDimensional E (S n x)]
    (stalkFrob : ∀ n x, Module.End E (S n x)) {r : ℕ}
    (rank : ∀ n, 0 < n → ∀ x, Module.finrank E (S n x) ≤ r)
    (pointwise : ∀ n, 0 < n → ∀ x, ∀ z ∈ ((stalkFrob n x).charpoly.map ι).roots,
      ‖z‖ ≤ ((Fintype.card (L n) : ℝ)) ^ ((w : ℝ)/2))
    {Y : Type*} [Fintype Y] (d : Y → ℕ) (pos : ∀ y, 0 < d y)
    {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module E (V y)] [∀ y, FiniteDimensional E (V y)]
    (localFrob : ∀ y, Module.End E (V y))
    {H₁ H₂ : Type*} [AddCommGroup H₁] [Module E H₁] [FiniteDimensional E H₁]
    [AddCommGroup H₂] [Module E H₂] [FiniteDimensional E H₂]
    (F₁ : Module.End E H₁) (F₂ : Module.End E H₂)
    (top : ∀ z ∈ (F₂.charpoly.map ι).roots, ‖z‖ ≤ (Fintype.card K : ℝ) ^ (((w : ℝ)+2)/2))
    (trace : ∀ n, 0 < n → (∀ y, d y ∣ n) →
      (∑ x, LinearMap.trace E (S n x) (stalkFrob n x)) +
        ∑ y, (d y : E) * LinearMap.trace E (V y) (localFrob y ^ (n/d y)) =
        LinearMap.trace E H₂ (F₂ ^ n) - LinearMap.trace E H₁ (F₁ ^ n)) :
    (∀ y, ∀ z ∈ ((localFrob y).charpoly.map ι).roots,
      ‖z‖ ≤ ((Fintype.card K : ℝ) ^ d y) ^ (((w : ℝ)+2)/2)) ∧
      ∀ z ∈ (F₁.charpoly.map ι).roots, ‖z‖ ≤ (Fintype.card K : ℝ) ^ (((w : ℝ)+2)/2) := by
  obtain ⟨C, count⟩ := affineCurve_subschemePointCount (K := K) dim j
  apply weakBoundaryFrobenius_of_curveTrace ι d pos localFrob F₁ F₂ (by positivity) w top
    (fun n ↦ affineSubschemePoints (K := K) j (L n))
    (fun n x ↦ LinearMap.trace E (S n x) (stalkFrob n x)) (C := C) (r := r) (by positivity) _ _ trace
  · intro n hn
    have bound := (count (L n)).2
    rw [Nat.card_eq_fintype_card, degree n hn] at bound
    exact_mod_cast bound
  · intro n hn x
    have bound := norm_trace_of_root_bound ι (stalkFrob n x) (pointwise n hn x)
    rw [Module.card_eq_pow_finrank (K := K) (V := L n), degree n hn, Nat.cast_pow,
      ← Real.rpow_pow_comm (by positivity : 0 ≤ (Fintype.card K : ℝ))] at bound
    exact bound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast rank n hn x) (by positivity))

end DimensionGrowth.Deligne
