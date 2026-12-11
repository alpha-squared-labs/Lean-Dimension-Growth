/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.GoodPrimes
public import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet

/-! Preservation of a fixed list of constructible conditions in the coefficient
space over ℤ at one prime of prescribed size (the two-prime differencing estimate). -/

public noncomputable section
open MvPolynomial NumberField
open scoped BigOperators

namespace DimensionGrowth

/-- A constructible set in an affine spectrum is tested by the vanishing
pattern of a fixed finite set of ring elements. -/
theorem constructible_zeroTests {R : Type*} [CommRing R] (W : Set (PrimeSpectrum R))
    (hW : Topology.IsConstructible W) :
    ∃ H : Finset R, ∀ p q : PrimeSpectrum R,
      (∀ f ∈ H, f ∈ p.asIdeal ↔ f ∈ q.asIdeal) → (p ∈ W ↔ q ∈ W) := by
  classical
  obtain ⟨T, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hW
  let tests (A : PrimeSpectrum.BasicConstructibleSetData R) :=
    insert A.f (Finset.univ.image A.g)
  refine ⟨T.biUnion tests, ?_⟩
  intro p q hpq
  have hchart (A : PrimeSpectrum.BasicConstructibleSetData R) (hA : A ∈ T) :
      p ∈ A.toSet ↔ q ∈ A.toSet := by
    have h (f) (hf : f ∈ tests A) := hpq f (Finset.mem_biUnion.mpr ⟨A,hA,hf⟩)
    have hg (j) := h (A.g j) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have hf := h A.f (Finset.mem_insert_self ..)
    simp only [PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff,
      PrimeSpectrum.mem_zeroLocus, Set.range_subset_iff, Set.singleton_subset_iff]
    exact and_congr (forall_congr' hg) (not_congr hf)
  simpa only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion, exists_prop] using
    exists_congr (fun A ↦ and_congr_right (hchart A))

/-- For a fixed integer polynomial there is one exponent for all fields,
all infinite places and all parameter tuples in the indicated local box. -/
theorem polynomial_archBound {p : ℕ} (f : Poly ℤ p) :
    ∃ d : ℕ, ∀ (K : Type) [Field K] (v : InfinitePlace K) (t : Vec K p) (T : ℝ),
      2 ≤ T → (∀ i, v (t i) ≤ T) → v (aeval t f) ≤ T^d := by
  induction f using MvPolynomial.induction_on with
  | C z =>
    refine ⟨z.natAbs, fun K _ v t T hT _ ↦ ?_⟩
    have hz : (z.natAbs : ℝ) ≤ (2:ℝ)^z.natAbs := by exact_mod_cast Nat.lt_two_pow_self.le
    have he : aeval t (C z) = (z : K) := by simp
    rw [he, v.map_intCast, Int.norm_eq_abs]
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact hz.trans (pow_le_pow_left₀ (by norm_num) hT _)
  | add f g fh gh =>
    obtain ⟨a, ha⟩ := fh
    obtain ⟨b, hb⟩ := gh
    refine ⟨max a b+1, fun K _ v t T hT ht ↦ ?_⟩
    have h1 : 1 ≤ T := by linarith
    rw [map_add, pow_succ]
    refine (v.val.add_le _ _).trans ?_
    have hf := (ha K v t T hT ht).trans (pow_le_pow_right₀ h1 (le_max_left a b))
    have hg := (hb K v t T hT ht).trans (pow_le_pow_right₀ h1 (le_max_right a b))
    exact (add_le_add hf hg).trans (by rw [← mul_two]; gcongr)
  | mul_X f i ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a+1, fun K _ v t T hT ht ↦ ?_⟩
    rw [map_mul, aeval_X, map_mul, pow_succ]
    exact mul_le_mul (ha K v t T hT ht) (ht i) (apply_nonneg ..) (pow_nonneg (by linarith) _)

/-- The field norm of a certificate evaluated on the integral parameter
box is bounded by a fixed power of its relative width. -/
theorem polynomialCertificate_norm {K : Type} [Field K] [NumberField K] {p : ℕ} (f : Poly ℤ p) :
    ∃ d : ℕ, ∀ (T : ℝ) (t : Vec (Integers K) p), 2 ≤ T →
      (∀ i, integralWidth (t i : K) T) →
      |(Algebra.norm ℚ ((aeval t f : Integers K) : K) : ℚ)| ≤ (T^d : ℝ) := by
  obtain ⟨d, hd⟩ := polynomial_archBound f
  let r := Module.finrank ℚ K
  refine ⟨d*r, fun T t hT ht ↦ ?_⟩
  have h1 : 1 ≤ T := by linarith
  have hv (v : InfinitePlace K) :
      v ((aeval t f : Integers K) : K) ≤ T^d := by
    have he : ((aeval t f : Integers K) : K) = aeval (fun i ↦ (t i : K)) f := by
      exact DFunLike.congr_fun (show (algebraMap (Integers K) K).comp (aeval t).toRingHom =
        (aeval (fun i ↦ (t i : K)) : Poly ℤ p →ₐ[ℤ] K).toRingHom by ext <;> simp) f
    rw [he]
    exact hd K v _ T hT fun i ↦ le_of_pow_le_pow_left₀
      (n := r) Module.finrank_pos.ne' (by linarith) (((ht i).2 v).trans (le_self_pow₀ h1 Module.finrank_pos.ne'))
  change (|(Algebra.norm ℚ ((aeval t f : Integers K) : K))| : ℚ) ≤ (T^_ : ℝ)
  rw [← InfinitePlace.prod_eq_abs_norm, pow_mul, show r = ∑ v : InfinitePlace K, v.mult from InfinitePlace.sum_mult_eq.symm, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (apply_nonneg ..) _)
    (fun v _ ↦ pow_le_pow_left₀ (apply_nonneg ..) (hv v) _)

/-- For an arbitrary fixed list of constructible subsets of Spec ℤ[t], one
degree-one prime preserves membership in all of them, in either direction.
The bound for the height scale is chosen before the coefficient tuple. -/
theorem constructibleGoodPrime (good : Claim.goodReduction) (K : Type) [Field K] [NumberField K]
    {p m : ℕ} (W : Fin m → Set (PrimeSpectrum (Poly ℤ p))) (hW : ∀ j, Topology.IsConstructible (W j))
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ X ≥ B^η, ∀ t : Vec (Integers K) p,
      (∀ i, integralWidth (t i : K) (B^A)) →
      ∃ q : PrimeSpectrum (Integers K), q.asIdeal ∈ primeDyad K X ∧ q.asIdeal.absNorm.Prime ∧
        ∀ j, let φ := (aeval t : Poly ℤ p →ₐ[ℤ] Integers K).toRingHom
             PrimeSpectrum.comap φ q ∈ W j ↔ PrimeSpectrum.comap φ ⟨⊥, inferInstance⟩ ∈ W j := by
  classical
  choose tests htests using fun j ↦ constructible_zeroTests (W j) (hW j)
  let H := Finset.univ.biUnion tests
  choose d hd using fun f : H ↦ polynomialCertificate_norm (K := K) f.val
  let D := Finset.univ.sup d
  let a := max 1 (max (H.card : ℝ) (A*D))
  obtain ⟨_, B₀, selectPrime⟩ := good.2 K 0 a η (le_max_left ..) hη
  refine ⟨max 2 B₀, ?_⟩
  intro B hB X hX t ht
  let φ := (aeval t : Poly ℤ p →ₐ[ℤ] Integers K).toRingHom
  let S := (H.image φ).erase 0
  have hB2 : 2 ≤ B := (le_max_left ..).trans hB
  have hB1 : 1 ≤ B := by linarith
  have hT : 2 ≤ B^A := hB2.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB1 hA)
  have hsize : (S.card : ℝ) ≤ a := (Nat.cast_le.mpr (Finset.card_erase_le.trans Finset.card_image_le)).trans
    ((le_max_left ..).trans (le_max_right ..))
  have hval (z) (hz : z ∈ S) : z ≠ 0 ∧ |(Algebra.norm ℚ (z : K) : ℚ)| ≤ B^a := by
    obtain ⟨hz₀, hmem⟩ := Finset.mem_erase.mp hz
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hmem
    refine ⟨hz₀, (hd ⟨f,hf⟩ (B^A) t hT ht).trans ?_⟩
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hB1)]
    apply Real.rpow_le_rpow_of_exponent_le hB1
    have hle := Finset.le_sup (f := d) (Finset.mem_univ (⟨f,hf⟩ : H))
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (zero_le_one.trans hA)).trans
      ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨I, hI, hprime, havoid⟩ := (selectPrime B ((le_max_right ..).trans hB)).2 S X hsize hX hval
  refine ⟨⟨I, hI.2.1⟩, hI, hprime, fun j ↦ htests j _ _ (fun f hf ↦ ?_)⟩
  change φ f ∈ I ↔ φ f ∈ (⊥ : Ideal (Integers K))
  rw [Ideal.mem_bot]
  refine ⟨fun h ↦ by_contra fun hn ↦ havoid (φ f) ?_ h, fun h ↦ h ▸ I.zero_mem⟩
  exact Finset.mem_erase.mpr ⟨hn, Finset.mem_image_of_mem φ
    (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hf⟩)⟩

end DimensionGrowth
