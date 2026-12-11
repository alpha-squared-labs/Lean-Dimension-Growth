/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.CentreCoefficientHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.IncidenceHeights
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

/-! The height gains from the highest part in the strong coefficient-height cutoff, including a drop in the
affine degree at one prime of an arbitrary number field. The ratio of the
two coefficient ideals is retained even when neither is principal. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical BigOperators
namespace DimensionGrowth

private theorem coefficientIdeal_ne_bot {R : Type} [CommRing R] {n : ℕ}
    {g : Poly R n} (ng : g ≠ 0) : affineCoefficientIdeal g ≠ ⊥ := by
  obtain ⟨a,ha⟩ := exists_coeff_ne_zero ng
  intro h
  have mem : g.coeff a ∈ affineCoefficientIdeal g := Ideal.subset_span (Set.mem_range_self a)
  rw [h,Ideal.mem_bot] at mem
  exact ha mem

theorem leadingPart_ne_zero {R : Type} [CommRing R] [Nontrivial R] {n : ℕ}
    {g : Poly R n} (ng : g ≠ 0) : homogeneousComponent g.totalDegree g ≠ 0 := by
  let a := MonomialOrder.degLex.degree g
  have top : a.degree = g.totalDegree := degree_degLexDegree
  apply support_nonempty.mp
  refine ⟨a,?_⟩
  rw [support_homogeneousComponent]
  exact Finset.mem_filter.mpr ⟨MonomialOrder.degLex.degree_mem_support ng,top⟩

/-- The weighted height sees the highest part with weight one at every
infinite place and with the content of the entire equation at finite places. -/
theorem leadingPart_content_height {K : Type} [Field K] [NumberField K] {n : ℕ}
    (g : Poly (Integers K) n) (ng : g ≠ 0) (T : ℝ) :
    let h := homogeneousComponent g.totalDegree g
    coeffHeight (MvPolynomial.map (algebraMap (Integers K) K) h) * (affineCoefficientIdeal h).absNorm ≤
      weightedCoefficientHeight g T * (affineCoefficientIdeal g).absNorm := by
  intro h
  let φ := algebraMap (Integers K) K
  let H := MvPolynomial.map φ h
  have supp : H.support = h.support := support_map_of_injective h RingOfIntegers.coe_injective
  let y (i : H.support) := h.coeff i.val
  obtain ⟨a,ha⟩ := support_nonempty.mpr (leadingPart_ne_zero ng)
  let witness : H.support := ⟨a,supp.symm ▸ ha⟩
  let : Nonempty H.support := ⟨witness⟩
  have member (i : H.support) : i.val ∈ g.support ∧ i.val.degree = g.totalDegree := by
    have hi : i.val ∈ h.support := supp ▸ i.property
    exact Finset.mem_filter.mp (support_homogeneousComponent _ g ▸ hi)
  have ny : y ≠ 0 := by
    intro z
    exact (mem_support_iff.mp ha) (congrFun z witness)
  have eqIdeal : Ideal.span (Set.range y) = affineCoefficientIdeal h := by
    apply le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨i,rfl⟩; exact Ideal.subset_span (Set.mem_range_self i.val)
    · rintro _ ⟨a,rfl⟩
      by_cases ha : a ∈ h.support
      · exact Ideal.subset_span (Set.mem_range_self (f := y) ⟨a,supp.symm ▸ ha⟩)
      · rw [notMem_support_iff.mp ha]; exact Ideal.zero_mem _
  have height := integralTupleHeight y ny
  have coords : (fun i ↦ (y i:K)) = fun i : H.support ↦ H.coeff i.val := by
    funext i; exact (coeff_map φ h i.val).symm
  rw [coords,eqIdeal] at height
  let R := T^((finrank ℚ K:ℝ)⁻¹)
  let A := affineWeightedLocal g g.totalDegree R
  have leA (v : InfinitePlace K) (i : H.support) : v (y i:K) ≤ A v := by
    obtain ⟨mem,top⟩ := member i
    have val := Finite.le_ciSup
      (fun d : g.support ↦ v (g.coeff d.val:K)*R^((d.val.degree:ℤ)-(g.totalDegree:ℤ))) ⟨i.val,mem⟩
    simpa only [A,affineWeightedLocal,y,h,coeff_homogeneousComponent,top,ite_true,sub_self,zpow_zero,mul_one] using val
  have nJ : ((affineCoefficientIdeal g).absNorm:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (mt Ideal.absNorm_eq_zero_iff.mp (coefficientIdeal_ne_bot ng))
  rw [affineWeightedHeight_factors g rfl,div_mul_cancel₀ _ nJ]
  calc
    _ = ∏ v : InfinitePlace K, (⨆ i, v (y i:K))^v.mult := height
    _ ≤ _ := Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun _ ↦ apply_nonneg ..) _)
      (fun v _ ↦ pow_le_pow_left₀ (Real.iSup_nonneg fun _ ↦ apply_nonneg ..) (ciSup_le (leA v)) _)

/-- The weighted height dominates the projective coefficient height of
the top form, for every integral model over a fixed number field. -/
theorem leadingPart_le_weightedHeight {K : Type} [Field K] [NumberField K] {n : ℕ}
    (g : Poly (Integers K) n) (ng : g ≠ 0) (T : ℝ) :
    coeffHeight (MvPolynomial.map (algebraMap (Integers K) K) (homogeneousComponent g.totalDegree g)) ≤
      weightedCoefficientHeight g T := by
  let h := homogeneousComponent g.totalDegree g
  have inc : affineCoefficientIdeal h ≤ affineCoefficientIdeal g := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    simp only [h,coeff_homogeneousComponent]
    split_ifs
    · exact Ideal.subset_span (Set.mem_range_self i)
    · exact Ideal.zero_mem _
  have nI := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
    (coefficientIdeal_ne_bot (leadingPart_ne_zero ng)))
  have norm : ((affineCoefficientIdeal g).absNorm:ℝ) ≤ (affineCoefficientIdeal h).absNorm :=
    Nat.cast_le.mpr (Nat.le_of_dvd nI (Ideal.absNorm_dvd_absNorm_of_le inc))
  have pos : 0 < ((affineCoefficientIdeal g).absNorm:ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (coefficientIdeal_ne_bot ng)))
  exact (mul_le_mul_iff_of_pos_right pos).mp ((mul_le_mul_of_nonneg_left norm
    (Height.mulHeight_pos _).le).trans (leadingPart_content_height g ng T))

/-- At a prime where the reduction is nonzero and loses degree, its
norm is a lower bound on the weighted height, independently of the box. -/
theorem degreeDrop_le_weightedHeight {K k : Type} [Field K] [NumberField K] [Field k] {n : ℕ}
    (g : Poly (Integers K) n) (red : Integers K →+* k) (sur : Function.Surjective red)
    (nr : MvPolynomial.map red g ≠ 0) (drop : (MvPolynomial.map red g).totalDegree < g.totalDegree) (T : ℝ) :
    ((RingHom.ker red).absNorm:ℝ) ≤ weightedCoefficientHeight g T := by
  let P := RingHom.ker red
  let J := affineCoefficientIdeal g
  let h := homogeneousComponent g.totalDegree g
  let I := affineCoefficientIdeal h
  have ng : g ≠ 0 := fun z ↦ nr (by simp [z])
  have hP := RingHom.ker_isMaximal_of_surjective red sur
  have coprime : IsCoprime P J := by
    obtain ⟨a,ha⟩ := exists_coeff_ne_zero nr
    rw [coeff_map] at ha
    exact Ideal.isCoprime_iff_sup_eq.mpr (hP.out.2 _ (left_lt_sup.mpr fun sub ↦
      ha (sub (Ideal.subset_span (Set.mem_range_self a)))))
  have inc : I ≤ P*J := by
    rw [Ideal.mul_eq_inf_of_isCoprime coprime]
    apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    dsimp only [h]
    rw [coeff_homogeneousComponent]
    split_ifs with top
    · refine ⟨?_,Ideal.subset_span (Set.mem_range_self a)⟩
      change red (g.coeff a) = 0
      rw [← coeff_map]
      exact notMem_support_iff.mp (fun mem ↦ drop.not_ge (top ▸ le_totalDegree mem))
    · exact Ideal.zero_mem _
  have iPos := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (coefficientIdeal_ne_bot (leadingPart_ne_zero ng)))
  have norm := Nat.le_of_dvd iPos (Ideal.absNorm_dvd_absNorm_of_le inc)
  rw [map_mul] at norm
  have jPos : 0 < (J.absNorm:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (coefficientIdeal_ne_bot ng)))
  apply (mul_le_mul_iff_of_pos_right jPos).mp
  calc
    (P.absNorm:ℝ)*J.absNorm ≤ I.absNorm := by exact_mod_cast norm
    _ ≤ _ := (le_mul_of_one_le_left (Nat.cast_nonneg I.absNorm) (Height.one_le_mulHeight _)).trans
      (leadingPart_content_height g ng T)

end DimensionGrowth
