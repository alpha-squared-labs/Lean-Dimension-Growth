/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.Polynomials.BoundaryDiscriminant
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.IncidenceHeights

/-! Passing from discriminant divisibility to the relative coefficient
height of a binary boundary factor. Normalizing by a coefficient of
maximal size at each infinite place gives the exact exponent 2m−2. -/

public noncomputable section
open Polynomial NumberField Module
open scoped Classical BigOperators
namespace DimensionGrowth

private theorem boundaryDiscr_arch (n : ℕ) :
    ∃ A ≥ (1:ℝ), ∀ (K : Type) [Field K] (v : InfinitePlace K) (f : Polynomial K),
      (∃ j : Fin (n+1), f.coeff j ≠ 0) →
      v (f.formDiscr n) ≤ A*(⨆ j : Fin (n+1), v (f.coeff j))^(2*n-2) := by
  obtain ⟨b,polynomialBound⟩ := polynomial_archBound (TauCeti.universalDiscr n)
  refine ⟨2^b,one_le_pow₀ (by norm_num),?_⟩
  intro K _ v f nonzero
  obtain ⟨j,nj⟩ := nonzero
  obtain ⟨i,maxi⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin (n+1) ↦ v (f.coeff i))
  let c := f.coeff i
  have cap (l : Fin (n+1)) : v (f.coeff l) ≤ v c := (Finite.le_ciSup _ l).trans_eq maxi.symm
  have cp : 0 < v c := (v.pos_iff.mpr nj).trans_le (cap j)
  let F := C c⁻¹*f
  have normalized (l : Fin (n+1)) : v (F.coeff l) ≤ 2 := by
    change v ((C c⁻¹*f).coeff l) ≤ 2
    rw [coeff_C_mul,map_mul,map_inv₀,inv_mul_eq_div]
    exact ((div_le_one cp).mpr (cap l)).trans one_le_two
  have small := polynomialBound K v (fun l : Fin (n+1) ↦ F.coeff l) 2 le_rfl normalized
  rw [← formDiscr_def,show F = C c⁻¹*f from rfl,formDiscr_C_mul,map_mul,map_pow,map_inv₀,inv_pow,
    inv_mul_eq_div] at small
  rw [← maxi]
  exact (div_le_iff₀ (pow_pos cp _)).mp small

private theorem truncatedContent {R : Type} [CommRing R] (f : Polynomial R) {n : ℕ} (d : f.natDegree ≤ n) :
    Ideal.span (Set.range fun i : Fin (n+1) ↦ f.coeff i) = f.contentIdeal := by
  apply le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨i,rfl⟩; exact f.coeff_mem_contentIdeal i
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_coeffs_iff.mp ha
    have dim := (le_natDegree_of_mem_supp i hi).trans d
    exact Ideal.subset_span (Set.mem_range_self (f := fun i : Fin (n+1) ↦ f.coeff i) ⟨i,by omega⟩)

/-- If the discriminant of a degree-m factor is nonzero and has the
prescribed extra power at a locally primitive prime, its coefficient
height pays for that power. No global primitive generator is required. -/
theorem boundaryDiscriminant_heightPower (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (f : Polynomial (Integers K)) (P : Ideal (Integers K)) (s : ℕ),
      f ≠ 0 → f.natDegree ≤ m → f.formDiscr m ≠ 0 → IsCoprime P f.contentIdeal →
      f.formDiscr m ∈ P^s → (P.absNorm:ℝ)^s ≤
        C*Height.mulHeight (fun j : Fin (m+1) ↦ (f.coeff j:K))^(2*m-2) := by
  obtain ⟨A,hA,arch⟩ := boundaryDiscr_arch m
  refine ⟨A^finrank ℚ K,one_le_pow₀ hA,?_⟩
  intro f P s nf df nd coprime depth
  let a (i : Fin (m+1)) := f.coeff i
  let I := f.contentIdeal
  let d := 2*m-2
  let φ := algebraMap (Integers K) K
  let H := Height.mulHeight (fun i ↦ (a i:K))
  have na : a ≠ 0 := fun z ↦ (leadingCoeff_ne_zero.mpr nf) (congrFun z ⟨f.natDegree,by omega⟩)
  have posI : 0 < (I.absNorm:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
    (mt f.contentIdeal_eq_bot_iff.mp nf)))
  have positive : 0 < (Ideal.span {f.formDiscr m}).absNorm := Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp nd))
  have inc : Ideal.span {f.formDiscr m} ≤ P^s*I^d := by
    rw [Ideal.mul_eq_inf_of_isCoprime (coprime.pow (m := s) (n := d)),Ideal.span_singleton_le_iff_mem]
    exact ⟨depth,formDiscr_mem_contentPow f m⟩
  have lower := Nat.le_of_dvd positive (Ideal.absNorm_dvd_absNorm_of_le inc)
  rw [map_mul,map_pow,map_pow] at lower
  let M (v : InfinitePlace K) := ⨆ i : Fin (m+1), v (a i:K)
  have loc (v : InfinitePlace K) : v (φ (f.formDiscr m)) ≤ A*(M v)^d := by
    have existsCoeff : ∃ j : Fin (m+1), (f.map φ).coeff j ≠ 0 := by
      refine ⟨⟨f.natDegree,by omega⟩,?_⟩
      rw [coeff_map]
      exact (map_ne_zero_iff φ RingOfIntegers.coe_injective).mpr (leadingCoeff_ne_zero.mpr nf)
    simpa only [formDiscr_map,coeff_map] using arch K v (f.map φ) existsCoeff
  have height : ∏ v : InfinitePlace K, (M v)^v.mult = H*I.absNorm := by
    simpa only [a,truncatedContent f df] using (integralTupleHeight a na).symm
  apply (mul_le_mul_iff_of_pos_right (pow_pos posI d)).mp
  calc
    (P.absNorm:ℝ)^s*I.absNorm^d ≤ ((Ideal.span {f.formDiscr m}).absNorm:ℝ) := by exact_mod_cast lower
    _ = ∏ v : InfinitePlace K, v (φ (f.formDiscr m))^v.mult := by
      rw [absNorm_span_eq_abs_fieldNorm,InfinitePlace.prod_eq_abs_norm]
    _ ≤ ∏ v : InfinitePlace K, (A*(M v)^d)^v.mult := Finset.prod_le_prod₀
      (fun v _ ↦ pow_nonneg (apply_nonneg ..) _) (fun v _ ↦ pow_le_pow_left₀ (apply_nonneg ..) (loc v) _)
    _ = _ := by
      simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq,
        pow_right_comm (M _) d,mul_assoc]
      rw [Finset.prod_pow,height,mul_pow]

end DimensionGrowth
