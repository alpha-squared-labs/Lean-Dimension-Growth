/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineDilationPoints
public import DimensionGrowth.Statements.Lattices
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.IncidenceHeights

/-! The weighted affine coefficient height of the ruled-slice and cubic threefold counts. Its
finite factor is the content of the original polynomial, including at primes dividing the
dilation. Keeping the original coefficients alongside the dilated ones preserves that ideal. -/

@[expose] public noncomputable section
open Module NumberField MvPolynomial
namespace DimensionGrowth

def dilationCoefficientPair {k ι : Type} [CommSemiring k] {n : ℕ}
    (f : Poly k n) (l : k) (index : ι → Fin n →₀ ℕ) : Fin 2 × ι → k :=
  fun j ↦ if j.1 = 0 then f.coeff (index j.2) else l^(index j.2).degree * f.coeff (index j.2)

def weightedCubicLocal {K : Type} [Field K] [NumberField K] {n : ℕ}
    (g : Poly (𝓞 K) n) (R : ℝ) (v : InfinitePlace K) : ℝ :=
  ⨆ e : g.support, v (g.coeff e.val : K) * R^((e.val.degree:ℤ)-3)

theorem weightedCubicHeight_factors {K : Type} [Field K] [NumberField K] {n : ℕ}
    (g : Poly (𝓞 K) n) (deg : g.totalDegree = 3) (B : ℝ) :
    weightedCoefficientHeight g B =
      (∏ v : InfinitePlace K, (weightedCubicLocal g (B^((finrank ℚ K:ℝ)⁻¹)) v)^v.mult) /
        (Ideal.span (Set.range g.coeff)).absNorm := by
  simp only [weightedCoefficientHeight,one_div]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  congr 1
  change sSup _ = sSup (Set.range _)
  congr 1
  ext a
  constructor
  · rintro ⟨e,mem,rfl⟩
    refine ⟨⟨e,mem⟩,?_⟩
    simp only [deg,Finsupp.degree_eq_sum,Nat.cast_sum,Nat.cast_ofNat]
  · rintro ⟨e,rfl⟩
    refine ⟨e.val,e.property,?_⟩
    simp only [deg,Finsupp.degree_eq_sum,Nat.cast_sum,Nat.cast_ofNat]

/-- The joint coefficient tuple has relative height at least B³M, with M
defined using all infinite places and the original coefficient ideal. -/
theorem weightedCoefficientHeight_dilation {K : Type} [Field K] [NumberField K] {n : ℕ}
    (g : Poly (𝓞 K) n) (deg : g.totalDegree = 3) (B : ℝ) (unit : 1 ≤ B)
    (l : ℕ) (scale : B^((finrank ℚ K:ℝ)⁻¹) ≤ l) :
    B^3 * weightedCoefficientHeight g B ≤ Height.mulHeight
      (dilationCoefficientPair (MvPolynomial.map (algebraMap (𝓞 K) K) g) (l:K) (fun e : g.support ↦ e.val)) := by
  classical
  let r := finrank ℚ K
  let R := B^((r:ℝ)⁻¹)
  have pos : 0 < R := Real.rpow_pos_of_pos (zero_lt_one.trans_le unit) _
  have power : R^r = B := Real.rpow_inv_natCast_pow (zero_le_one.trans unit) finrank_pos.ne'
  have ng : g ≠ 0 := by rintro rfl; simp at deg
  obtain ⟨e₀,he⟩ := (support_nonempty.mpr ng)
  let o : g.support := ⟨e₀,he⟩
  let : Nonempty g.support := ⟨o⟩
  let z := dilationCoefficientPair g (l:𝓞 K) (fun e : g.support ↦ e.val)
  let I := Ideal.span (Set.range g.coeff)
  have raw (e : g.support) : z (0,e) = g.coeff e.val := by simp [z,dilationCoefficientPair]
  have scaled (e : g.support) : z (1,e) = (l:𝓞 K)^e.val.degree * g.coeff e.val := by simp [z,dilationCoefficientPair]
  have nz : z ≠ 0 := fun h ↦ (mem_support_iff.mp he) ((raw o).symm.trans (congrFun h (0,o)))
  have content : Ideal.span (Set.range z) = I := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨⟨j,e⟩,rfl⟩
      have mem : g.coeff e.val ∈ I := Ideal.subset_span ⟨_,rfl⟩
      fin_cases j
      · exact (raw e) ▸ mem
      · change z (1,e) ∈ I
        rw [scaled]; exact I.mul_mem_left _ mem
    · apply Ideal.span_le.mpr
      rintro _ ⟨e,rfl⟩
      by_cases h : e ∈ g.support
      · exact Ideal.subset_span ⟨(0,⟨e,h⟩),raw _⟩
      · rw [notMem_support_iff.mp h]; exact Ideal.zero_mem _
  have ni : 0 < (I.absNorm:ℝ) := by
    have mem : g.coeff e₀ ∈ I := Ideal.subset_span ⟨_,rfl⟩
    have nb : I ≠ ⊥ := by intro bot; rw [bot] at mem; exact (mem_support_iff.mp he) mem
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp nb)
  let A (v : InfinitePlace K) := ⨆ e : g.support, v (g.coeff e.val : K) * R^((e.val.degree:ℤ)-3)
  let Z (v : InfinitePlace K) := ⨆ j, v (z j : K)
  have apos (v) : 0 ≤ A v := (mul_nonneg (apply_nonneg v _) (zpow_nonneg pos.le _)).trans
    (Finite.le_ciSup (fun e : g.support ↦ v (g.coeff e.val : K) * R^((e.val.degree:ℤ)-3)) o)
  have localBound (v : InfinitePlace K) : R^3 * A v ≤ Z v := by
    rw [mul_comm,← le_div_iff₀ (pow_pos pos 3)]
    apply ciSup_le
    intro e
    rw [zpow_sub₀ pos.ne',zpow_natCast,show R^(3:ℤ) = R^3 from zpow_natCast R 3]
    have term : v (g.coeff e.val : K) * R^e.val.degree ≤ v (z (1,e) : K) := by
      rw [scaled]
      change _ ≤ v ((algebraMap (𝓞 K) K) ((l:𝓞 K)^e.val.degree * g.coeff e.val))
      rw [map_mul,map_pow,map_natCast,map_mul,map_pow,v.map_natCast,mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le scale _) (apply_nonneg v (g.coeff e.val : K))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (term.trans (Finite.le_ciSup (fun j ↦ v (z j:K)) ((1:Fin 2),e))) (pow_nonneg pos.le 3)
  have weight : weightedCoefficientHeight g B = (∏ v, (A v)^v.mult) / I.absNorm :=
    weightedCubicHeight_factors g deg B
  have coords : (fun j ↦ (z j : K)) = dilationCoefficientPair (MvPolynomial.map (algebraMap (𝓞 K) K) g)
      (l:K) (fun e : g.support ↦ e.val) := by
    funext ⟨j,e⟩; fin_cases j <;> simp [z,dilationCoefficientPair,coeff_map]
  have height := integralTupleHeight z nz
  rw [content,coords] at height
  have pr : (R^3)^(finrank ℚ K) = B^3 := by rw [← pow_mul,Nat.mul_comm,pow_mul,power]
  rw [weight,mul_div_assoc',div_le_iff₀ ni,height]
  calc
    B^3 * ∏ v, (A v)^v.mult = ∏ v, (R^3 * A v)^v.mult := by
      simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq,pr]
    _ ≤ _ := Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (mul_nonneg (pow_nonneg pos.le _) (apos v)) _)
      (fun v _ ↦ pow_le_pow_left₀ (mul_nonneg (pow_nonneg pos.le _) (apos v)) (localBound v) _)

end DimensionGrowth
