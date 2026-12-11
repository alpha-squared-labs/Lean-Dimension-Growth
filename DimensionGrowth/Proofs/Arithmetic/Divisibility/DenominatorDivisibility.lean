/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.IncidenceHeights
import Mathlib.RingTheory.Ideal.Operations

/-! Binary homogeneous denominators. Integrality of the affine coordinates
gives a fixed multiple divisible by each linear factor, in the field of its
root. The proof keeps the content of the original parameter. -/

public noncomputable section
open NumberField MvPolynomial
open scoped BigOperators

namespace DimensionGrowth

/-- A single nonzero rational integer lies in the content of the chosen
balanced coordinates of every point of P¹(K). -/
theorem balancedBinaryContent (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ p : Point K 2, ∃ z : Fin 2 → 𝓞 K,
      (∃ a : K, a ≠ 0 ∧ (fun i ↦ (z i : K)) = a • p.rep) ∧
      (fun i ↦ (z i : K)) ∈ integralBox K 2 (C*p.mulHeight) ∧
      (m : 𝓞 K) ∈ Ideal.span (Set.range z) := by
  classical
  obtain ⟨c,_,balance⟩ := balancedRepresentative K
  let C := max 1 c
  refine ⟨C, le_max_left .., (⌈C⌉₊).factorial, Nat.factorial_ne_zero _, ?_⟩
  intro p
  obtain ⟨a, ha, box⟩ := balance 2 p
  let z (i : Fin 2) : 𝓞 K := ⟨(a • p.rep) i, box.1 i⟩
  have hz : z ≠ 0 := fun h ↦ smul_ne_zero ha p.rep_ne_zero (funext fun i ↦ congrArg Subtype.val (congrFun h i))
  let I := Ideal.span (Set.range z)
  have hI : I ≠ ⊥ := by
    intro h
    exact hz (funext fun i ↦ by
      have mem : z i ∈ I := Ideal.subset_span (Set.mem_range_self i)
      simpa [h] using mem)
  have hN : I.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hI
  have b₀ : 0 < C*p.mulHeight := mul_pos (zero_lt_one.trans_le (le_max_left ..)) p.mulHeight_pos
  have inBox : (fun i ↦ (z i : K)) ∈ integralBox K 2 (C*p.mulHeight) :=
    ⟨fun i ↦ (z i).property,fun i v ↦ (box.2 i v).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) p.mulHeight_pos.le)⟩
  refine ⟨z,⟨a,ha,rfl⟩,inBox,?_⟩
  have hH : Height.mulHeight (fun i ↦ (z i : K)) = p.mulHeight := by
    change Height.mulHeight (a • p.rep) = _
    rw [Height.mulHeight_smul_eq_mulHeight _ ha]
    simpa only [Projectivization.mulHeight_mk] using congrArg Projectivization.mulHeight p.mk_rep
  let r := Module.finrank ℚ K
  let R := (C*p.mulHeight)^((r:ℝ)⁻¹)
  have hR : 0 ≤ R := Real.rpow_nonneg b₀.le _
  have hpow : R^r = C*p.mulHeight := Real.rpow_inv_natCast_pow b₀.le Module.finrank_pos.ne'
  have hn : (I.absNorm : ℝ) ≤ C := by
    apply le_of_mul_le_mul_right (a := p.mulHeight) _ p.mulHeight_pos
    rw [mul_comm (I.absNorm:ℝ), ← hH, integralTupleHeight z hz,hH]
    calc
      _ ≤ ∏ v : InfinitePlace K, R^v.mult := Finset.prod_le_prod₀ (fun v _ ↦ by
          apply pow_nonneg
          exact (apply_nonneg v (z 0 : K)).trans (Finite.le_ciSup_of_le 0 le_rfl))
        (fun v _ ↦ pow_le_pow_left₀ ((apply_nonneg v (z 0 : K)).trans (Finite.le_ciSup_of_le 0 le_rfl))
          (ciSup_le fun i ↦ le_of_pow_le_pow_left₀ Module.finrank_pos.ne' hR ((inBox.2 i v).trans_eq hpow.symm)) _)
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]; exact hpow
  have hd := Nat.dvd_factorial (Nat.pos_of_ne_zero hN) (show I.absNorm ≤ ⌈C⌉₊ by
    exact_mod_cast hn.trans (Nat.le_ceil C))
  obtain ⟨b,hb⟩ := hd
  rw [hb,Nat.cast_mul]
  exact I.mul_mem_right _ I.absNorm_mem

/-- The signed determinant of the root coordinates and the parameter
divides a fixed product of the nonvanishing numerator at the root and
a power of any element in the parameter content. This identity also
covers a root at infinity. -/
theorem binaryPole_divides {R : Type*} [CommRing R] {e : ℕ} (F G : Poly R 2)
    (hf : F.IsHomogeneous e) (hg : G.IsHomogeneous e) (u z : Fin 2 → R) (root : eval u F = 0)
    (ratio : eval z F ∣ eval z G) {c : R} (content : c ∈ Ideal.span (Set.range z)) :
    z 0*u 1-z 1*u 0 ∣ eval u G * c^(2*e) := by
  let I := Ideal.span {z 0*u 1-z 1*u 0}
  let π := Ideal.Quotient.mk I
  have determinant : π (z 0)*π (u 1) - π (z 1)*π (u 0) = 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have scale (i : Fin 2) : π (u i) • (π ∘ z) = π (z i) • (π ∘ u) := by
    ext j
    fin_cases i <;> fin_cases j <;> simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    · exact mul_comm ..
    · exact (mul_comm ..).trans (sub_eq_zero.mp determinant).symm
    · exact (mul_comm ..).trans (sub_eq_zero.mp determinant)
    · exact mul_comm ..
  have equiv (P : Poly R 2) (hp : P.IsHomogeneous e) (i : Fin 2) :
      π (u i)^e * π (eval z P) = π (z i)^e * π (eval u P) := by
    have mapval (x : Fin 2 → R) : eval (π ∘ x) (MvPolynomial.map π P) = π (eval x P) := by
      rw [eval_map, eval₂_comp]
    have eq := congrArg (fun v ↦ eval v (MvPolynomial.map π P)) (scale i)
    simpa only [(hp.map π).eval_smul, mapval] using eq
  have part (i : Fin 2) : eval u G * z i^e ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π _ = 0
    rw [map_mul, map_pow, mul_comm, ← equiv G hg i]
    obtain ⟨b,hb⟩ := ratio
    rw [hb,map_mul,← mul_assoc,equiv F hf,root,map_zero,mul_zero,zero_mul]
  let J := Ideal.span (Set.range (fun i ↦ z i^e))
  have cpow : c^(2*e) ∈ J := by
    obtain ⟨v,hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp content
    rw [Fin.sum_univ_two] at hv
    rw [← hv]
    apply J.add_pow_mem_of_pow_mem_of_le (m := e) (n := e)
    · rw [mul_pow]
      exact J.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self 0))
    · rw [mul_pow]
      exact J.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self 1))
    · omega
  obtain ⟨v,hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp cpow
  apply Ideal.mem_span_singleton.mp
  change eval u G * c^(2*e) ∈ I
  rw [← hv, Finset.mul_sum]
  exact I.sum_mem fun i _ ↦ by rw [mul_left_comm]; exact I.mul_mem_left _ (part i)

end DimensionGrowth
