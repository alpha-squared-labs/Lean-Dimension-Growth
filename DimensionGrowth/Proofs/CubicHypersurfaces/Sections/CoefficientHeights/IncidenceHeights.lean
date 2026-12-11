/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
/-
The comparison of tuple heights adapts the corresponding lemmas of the
Tau Ceti contributors (2026), released under Apache 2.0.
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.IncidenceElimination
public import TauCeti.NumberTheory.Height.Polynomial.Factor
import TauCeti.NumberTheory.Height.Evaluation
import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic
import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-! Relative heights of roots in finite incidence fibres over a fixed number field. -/

public noncomputable section
open Height NumberField Module MvPolynomial
open scoped BigOperators

namespace DimensionGrowth

theorem integralTupleHeight {K ι : Type*} [Field K] [NumberField K] [Finite ι]
    (x : ι → 𝓞 K) (hx : x ≠ 0) :
    mulHeight (fun i ↦ (x i : K)) * (Ideal.span (Set.range x)).absNorm =
      ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult := by
  have h : (fun i ↦ (x i : K)) ≠ 0 := mt RingOfIntegers.coe_tuple_eq_zero_iff.mp hx
  rw [NumberField.mulHeight_eq h, mul_assoc, mul_comm (∏ᶠ _, _),
    absNorm_mul_finprod_finitePlace_eq_one hx, mul_one]

private theorem integralTupleHeight_extension {K E ι : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [Finite ι] (x : ι → 𝓞 K) :
    mulHeight (fun i ↦ algebraMap K E (x i)) = mulHeight (fun i ↦ (x i : K)) ^ finrank K E := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [← Pi.zero_def]
  let z : ι → 𝓞 E := fun i ↦ algebraMap (𝓞 K) (𝓞 E) (x i)
  have hz : z ≠ 0 := by
    contrapose hx
    funext i
    exact (map_eq_zero_iff _ (RingOfIntegers.algebraMap.injective K E)).mp (congrFun hx i)
  have hrange : Set.range z = algebraMap (𝓞 K) (𝓞 E) '' Set.range x := Set.range_comp ..
  have hN : (Ideal.span (Set.range z)).absNorm = (Ideal.span (Set.range x)).absNorm ^ finrank K E := by
    rw [hrange, ← Ideal.map_span, Ideal.absNorm_algebraMap,
      ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E) E]
  have hN₀ : ((Ideal.span (Set.range z)).absNorm : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_eq_bot]
    simpa [funext_iff] using hz
  refine mul_right_cancel₀ hN₀ ?_
  have hxz (i : ι) : (z i : E) = algebraMap K E (x i) := by simp [z, ← IsScalarTower.algebraMap_apply]
  rw [← funext hxz, integralTupleHeight z hz, hN, Nat.cast_pow, ← mul_pow, integralTupleHeight x hx]
  simp_rw [hxz, ← InfinitePlace.comap_apply, InfinitePlace.prod_comap_pow_mult
    (fun v : InfinitePlace K ↦ ⨆ i, v (x i)), pow_mul, Finset.prod_pow]

/-- For the relative height of tuples, extending the field raises the
height to the extension degree. -/
theorem relativeTupleHeight_extension {K E ι : Type*} [Field K] [NumberField K] [Field E]
    [NumberField E] [Algebra K E] [Finite ι] (x : ι → K) :
    mulHeight (algebraMap K E ∘ x) = mulHeight x ^ finrank K E := by
  obtain ⟨⟨b, hb⟩, hbx⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) x
  choose y hy using hbx
  have hb₀ : (b : K) ≠ 0 := by simpa using nonZeroDivisors.ne_zero hb
  have hxy : (b : K) • x = fun i ↦ (y i : K) := by ext i; simpa [Algebra.smul_def] using (hy i).symm
  rw [← mulHeight_smul_eq_mulHeight x hb₀, ← mulHeight_smul_eq_mulHeight _
    ((map_ne_zero (algebraMap K E)).mpr hb₀), hxy, ← integralTupleHeight_extension]
  congr 1
  ext i
  simp [← congrFun hxy i]

/-- For every extension E/K the normalized height of a root of P is bounded
in terms of the degree and the coefficient height over K alone. -/
theorem relativeRootHeight {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E] (P : Polynomial K) (hP : P ≠ 0) (z : E)
    (hz : (P.map (algebraMap K E)).IsRoot z) :
    mulHeight₁ z ^ (1/(finrank K E : ℝ)) ≤ 2^(finrank ℚ K * P.natDegree) * P.mulHeight := by
  let g := P.map (algebraMap K E)
  have hg : g ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap K E).injective).mpr hP
  have hd : g.natDegree = P.natDegree := Polynomial.natDegree_map ..
  have hH : g.mulHeight = P.mulHeight ^ finrank K E := by
    rw [g.mulHeight_eq_coeff_of_natDegree_lt (hd.trans_lt (Nat.lt_succ_self _)),
      P.mulHeight_eq_coeff_of_natDegree_lt (Nat.lt_succ_self _)]
    simpa only [g, Polynomial.coeff_map, Function.comp_def] using
      relativeTupleHeight_extension (E := E) (fun i : Fin (P.natDegree+1) ↦ P.coeff i)
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hz
  have hQ₀ : Q ≠ 0 := fun h ↦ hg (by rw [show g = _ from hQ, h, mul_zero])
  have hbound := Polynomial.mulHeight_mulHeight_le_two_pow_mul_mulHeight _ Q
    (Polynomial.X_sub_C_ne_zero z) hQ₀
  rw [show (Polynomial.X - Polynomial.C z) * Q = g from hQ.symm,
    Polynomial.mulHeight_X_sub_C, hd, hH] at hbound
  have hexp : finrank ℚ E * P.natDegree = (finrank ℚ K * P.natDegree) * finrank K E := by
    rw [← Module.finrank_mul_finrank ℚ K E]
    ring
  rw [hexp, pow_mul, ← mul_pow] at hbound
  have hle := (le_mul_of_one_le_right (mulHeight₁_pos z).le Q.one_le_mulHeight).trans hbound
  rw [one_div]
  exact (Real.rpow_le_rpow (mulHeight₁_pos z).le hle (by positivity)).trans_eq
    (Real.pow_rpow_inv_natCast (mul_nonneg (by positivity) P.mulHeight_pos.le) (Nat.ne_of_gt finrank_pos))

/-- Height of a fixed integer polynomial evaluated at an affine parameter tuple. -/
theorem parameterHeight {K : Type} [Field K] [NumberField K] {p : ℕ} (P : Poly ℤ p) :
    ∃ (C : ℝ) (A : ℕ), 0 < C ∧ ∀ t : Vec K p,
      mulHeight₁ (aeval t P) ≤ C*mulHeight (Fin.snoc t 1)^A := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · exact ⟨1, 0, zero_lt_one, by simp⟩
  let C := (∑ v ∈ P.support, |(P.coeff v:ℝ)|) ^ totalWeight K
  refine ⟨max C 1, ∑ i, P.degreeOf i, lt_of_lt_of_le zero_lt_one (le_max_right ..), ?_⟩
  intro t
  have ht (i : Fin p) : mulHeight₁ (t i) ≤ mulHeight (Fin.snoc t 1) := by
    rw [mulHeight₁_eq_mulHeight]
    let a : Fin 2 → Fin (p+1) := ![i.castSucc, Fin.last p]
    have h : Fin.snoc t 1 ∘ a = ![t i, 1] := by ext j; fin_cases j <;> simp [a]
    rw [← h]
    exact mulHeight_comp_le _ _
  refine (mulHeight₁_aeval_le hP (fun i ↦ le_rfl) t).trans ?_
  change C * _ ≤ _
  rw [← Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul (le_max_left ..) (Finset.prod_le_prod₀ (fun i _ ↦ by positivity)
    (fun i _ ↦ pow_le_pow_left₀ (mulHeight₁_pos _).le (ht i) _)) (by positivity)
    ((zero_le_one' ℝ).trans (le_max_right ..))

/-- Specializing a fixed equation in ℤ[t][X] bounds the height of its
coefficient tuple by a fixed power of the affine parameter height. -/
theorem specializedPolynomial_height {K : Type} [Field K] [NumberField K] {p : ℕ}
    (P : Polynomial (Poly ℤ p)) :
    ∃ (C : ℝ) (A : ℕ), 0 < C ∧ ∀ t : Vec K p,
      (P.map (eval₂Hom (Int.castRingHom K) t)).mulHeight ≤ C * mulHeight (Fin.snoc t 1)^A := by
  classical
  let s := P.natDegree+1
  choose C A hC hA using fun i : Fin s ↦ parameterHeight (K := K) (P.coeff i)
  refine ⟨∏ i, C i, ∑ i, A i, Finset.prod_pos fun i _ ↦ hC i, ?_⟩
  intro t
  let φ := eval₂Hom (Int.castRingHom K) t
  rw [(P.map φ).mulHeight_eq_coeff_of_natDegree_lt (lt_of_le_of_lt (Polynomial.natDegree_map_le ..)
    (Nat.lt_succ_self _))]
  let y (i : Fin s) := φ (P.coeff i)
  simp only [Polynomial.coeff_map]
  change mulHeight y ≤ _
  calc
    _ ≤ ∏ i, mulHeight₁ (y i) := (mulHeight_le_mulHeightAff y).trans (mulHeightAff_le_prod_mulHeight₁ y)
    _ ≤ ∏ i, (C i * mulHeight (Fin.snoc t 1)^A i) :=
      Finset.prod_le_prod₀ (fun i _ ↦ (mulHeight₁_pos _).le) (fun i _ ↦ hA i t)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Relative height for a coordinate with finite geometric image.
The field of this one value can differ from the fields of the witnesses. -/
theorem finiteCoordinateHeight_bound (K : Type) [Field K] [NumberField K] (p n : ℕ)
    (eqs neqs : List (Poly ℤ (p+n))) : ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
    ∀ (t : Vec K p) (i : Fin n), let t' := extendVec (algebraMap K (Alg K)) t
      let S := (fun x : Vec (Alg K) n ↦ x i) '' incidenceFibre eqs neqs t'
      S.Finite → ∀ (E : Type) [Field E] [NumberField E] [Algebra K E] [FiniteDimensional K E]
        (ι : E →ₐ[K] Alg K) (z : E), ι z ∈ S →
          mulHeight₁ z ^ (1/(finrank K E:ℝ)) ≤ C * mulHeight (Fin.snoc t 1)^A := by
  classical
  choose B hB using finiteCoordinate_eliminants eqs neqs (n := n) (p := p)
  let W := Finset.univ.biUnion B
  choose C A hC hA using fun f : W ↦ specializedPolynomial_height (K := K) f.val
  let weight (f : W) := (2:ℝ)^(finrank ℚ K * f.val.natDegree) * C f
  let D := Finset.univ.sup A + 1
  have hw (f : W) : 0 < weight f := mul_pos (by positivity) (hC f)
  have hsum : 0 ≤ ∑ f, weight f := Finset.sum_nonneg (fun f _ ↦ (hw f).le)
  refine ⟨(∑ f, weight f)+1, (D:ℝ), by positivity, by dsimp [D]; positivity, ?_⟩
  intro t i t' S hfin E _ _ _ _ ι z hz
  obtain ⟨x,mem,same⟩ := hz
  obtain ⟨f, hfi, hf, hroot⟩ := hB i (Alg K) t' hfin x mem
  let w : W := ⟨f, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hfi⟩⟩
  let φ := eval₂Hom (Int.castRingHom K) t
  let θ := eval₂Hom (Int.castRingHom (Alg K)) t'
  have hθ : (algebraMap K (Alg K)).comp φ = θ := by ext j <;> simp [φ, θ, t', extendVec]
  let P := f.map φ
  have hmap : P.map (algebraMap K (Alg K)) = f.map θ := by simp only [P, Polynomial.map_map, hθ]
  have hP : P ≠ 0 := fun h ↦ hf (hmap ▸ by rw [h, Polynomial.map_zero])
  have hι : ι.toRingHom.comp (algebraMap K E) = algebraMap K (Alg K) := ι.comp_algebraMap
  have hE : (P.map (algebraMap K E)).IsRoot z := by
    apply Polynomial.IsRoot.of_map (f := ι.toRingHom) _ ι.injective
    rw [Polynomial.map_map, hι, hmap]
    exact same ▸ hroot
  have hx := relativeRootHeight P hP z hE
  have hdeg : finrank ℚ K * P.natDegree ≤ finrank ℚ K * f.natDegree :=
    Nat.mul_le_mul_left _ (Polynomial.natDegree_map_le ..)
  have hconst : weight w ≤ (∑ f, weight f)+1 := (Finset.single_le_sum
    (s := Finset.univ) (fun f _ ↦ (hw f).le) (Finset.mem_univ w)).trans (by linarith)
  have hpow : A w ≤ D := (Finset.le_sup (f := A) (Finset.mem_univ w)).trans (Nat.le_add_right ..)
  rw [Real.rpow_natCast]
  calc
    _ ≤ 2^(finrank ℚ K * P.natDegree) * P.mulHeight := hx
    _ ≤ (2:ℝ)^(finrank ℚ K * f.natDegree) * (C w * mulHeight (Fin.snoc t 1)^A w) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) hdeg) (hA w t) P.mulHeight_pos.le (by positivity)
    _ = weight w * mulHeight (Fin.snoc t 1)^A w := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul hconst (pow_le_pow_right₀ (one_le_mulHeight _) hpow)
      (pow_nonneg (mulHeight_pos _).le _) ((hw w).le.trans hconst)

/-- Coordinate heights of every point of a finite geometric incidence fibre.
The constants are chosen over K before its parameter or the field of the point. -/
theorem finiteIncidenceHeight_bound : finiteIncidenceHeights := by
  intro K _ _ p n eqs neqs
  obtain ⟨C,A,pos,exponent,bound⟩ := finiteCoordinateHeight_bound K p n eqs neqs
  refine ⟨C,A,pos,exponent,?_⟩
  intro t t' F S hfin E _ _ _ _ ι z hz i
  have eq : S = incidenceFibre eqs neqs t' := by
    ext x
    simp [S,F,incidenceFibre,eval_map]
  exact bound t i ((eq ▸ hfin).image _) E ι (z i) ⟨_,eq ▸ hz,rfl⟩

end DimensionGrowth
