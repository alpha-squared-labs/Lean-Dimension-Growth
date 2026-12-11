/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Lattices
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Comparing the original determinant with column-generator bounds that can
be chosen separately at each precision. -/

public noncomputable section
open scoped BigOperators
open Matrix IsLocalRing
namespace DimensionGrowth

/-- A residue map of positive characteristic out of a characteristic-zero
domain has nonzero kernel, also at ramified primes. -/
theorem residueKernel_ne_bot {R k : Type*} [CommRing R] [CharZero R] [Field k]
    (red : R →+* k) (hchar : 0 < ringChar k) : RingHom.ker red ≠ ⊥ := by
  intro h
  have hmem : (ringChar k : R) ∈ RingHom.ker red := by simp [RingHom.mem_ker]
  rw [h, Ideal.mem_bot] at hmem
  exact hchar.ne' (Nat.cast_eq_zero.mp hmem)

/-- All the columns have simultaneous lifts from a module on `b` generators
after reducing modulo `I^j`. The factors may depend on the precision. -/
@[expose] def columnApproximation {R ι : Type*} [CommRing R] (I : Ideal R) (A : Matrix ι ι R)
    (j b : ℕ) : Prop :=
  ∃ (U : Matrix ι (Fin b) R) (V : Matrix (Fin b) ι R),
    ∀ i l, A i l - (U*V) i l ∈ I^j

private theorem columnApproximation_mul {R ι : Type*} [CommRing R] [Fintype ι]
    {I : Ideal R} {A : Matrix ι ι R} {j b : ℕ} (h : columnApproximation I A j b)
    (L Q : Matrix ι ι R) : columnApproximation I (L*A*Q) j b := by
  obtain ⟨U, V, hUV⟩ := h
  let φ := Ideal.Quotient.mk (I^j)
  have he : A.map φ = (U*V).map φ := Matrix.ext fun i l ↦ Ideal.Quotient.eq.mpr (hUV i l)
  refine ⟨L*U, V*Q, fun i l ↦ Ideal.Quotient.eq.mp ?_⟩
  change ((L*A*Q).map φ) i l = (((L*U)*(V*Q)).map φ) i l
  have eq := congrArg (fun Z ↦ L.map φ * Z * Q.map φ) he
  simpa only [Matrix.map_mul, Matrix.mul_assoc] using congrFun (congrFun eq i) l

/-- A diagonal entry of Smith order below `j` survives at precision `j`.
Restrict a proposed low-rank approximation to all such indices. After removing
the respective row powers of the uniformizer, its reduction is diagonal with
unit entries. Hence its rank is at least the number of these indices. -/
theorem smithPrecision_count {R ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Fintype ι] [DecidableEq ι] (ϖ : R) (hϖ : Irreducible ϖ) (e : ι → ℕ) (u : ι → Rˣ)
    (j b : ℕ) (h : columnApproximation (maximalIdeal R)
      (diagonal fun i ↦ (u i : R)*ϖ^(e i)) j b) :
    (Finset.univ.filter (fun i ↦ e i < j)).card ≤ b := by
  classical
  let T := Finset.univ.filter fun i ↦ e i < j
  let D := diagonal fun i ↦ (u i : R)*ϖ^(e i)
  obtain ⟨U, V, hUV⟩ := h
  let B := U*V
  have hd (i l) : ϖ^j ∣ D i l - B i l := by
    simpa only [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hUV i l
  choose c hc using hd
  have ltj (i : T) : e i < j := (Finset.mem_filter.mp i.property).2
  let H : Matrix T T R := of fun i l ↦
    diagonal (fun i : T ↦ (u i : R)) i l - ϖ^(j-e i)*c i l
  have hfac : diagonal (fun i : T ↦ ϖ^(e i)) * H = B.submatrix Subtype.val Subtype.val := by
    ext i l
    have hp : ϖ^(e i)*ϖ^(j-e i) = ϖ^j := by rw [← pow_add, Nat.add_sub_of_le (ltj i).le]
    have hrow := hc i l
    change D i l - B i l = _ at hrow
    rw [diagonal_mul, submatrix_apply]
    simp only [H, of_apply, mul_sub, ← mul_assoc, hp]
    by_cases hil : i = l
    · subst l
      simp [D] at hrow ⊢
      linear_combination hrow
    · have hv : i.val ≠ l.val := fun hv ↦ hil (Subtype.ext hv)
      simp [D, diagonal_apply_ne _ hv, diagonal_apply_ne _ hil] at hrow ⊢
      linear_combination hrow
  let ρ := residue R
  have hπ : ρ ϖ = 0 := (residue_eq_zero_iff _).mpr
    (hϖ.maximalIdeal_eq ▸ Ideal.subset_span (Set.mem_singleton _))
  have hred : H.map ρ = diagonal (fun i : T ↦ ρ (u i : R)) := by
    ext i l
    have hpos : j-e i ≠ 0 := by have := ltj i; omega
    by_cases hil : i = l
    · subst l; simp [H, hπ, hpos]
    · simp [H, diagonal, hil, hπ, hpos]
  have hH : H.det ≠ 0 := by
    intro hz
    have he : ρ H.det = (H.map ρ).det := ρ.map_det H
    rw [hz, map_zero, hred, det_diagonal] at he
    exact (Finset.prod_ne_zero_iff.mpr (fun (i : T) _ ↦ ((u i.val).isUnit.map ρ).ne_zero)) he.symm
  have hn : (B.submatrix (fun i : T ↦ i.val) Subtype.val).det ≠ 0 := by
    rw [← hfac, det_mul, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ hϖ.ne_zero) hH
  calc
    T.card = (B.submatrix (fun i : T ↦ i.val) (fun i : T ↦ i.val)).rank :=
      (Fintype.card_coe T).symm.trans (rank_of_det_ne_zero hn).symm
    _ ≤ B.rank := B.rank_submatrix_le _ _
    _ ≤ U.rank := rank_mul_le_left U V
    _ ≤ b := (U.rank_le_card_width).trans_eq (Fintype.card_fin _)

private theorem precisionDeficits_le {ι : Type*} [Fintype ι] (e : ι → ℕ) (b : ℕ → ℕ)
    (J : ℕ) (h : ∀ j < J, (Finset.univ.filter (fun i ↦ e i < j+1)).card ≤ b (j+1)) :
    ∑ j ∈ Finset.range J, (Fintype.card ι - b (j+1)) ≤ ∑ i, e i := by
  classical
  calc
    _ ≤ ∑ j ∈ Finset.range J, ∑ i, if j < e i then 1 else 0 := by
      apply Finset.sum_le_sum
      intro j hj
      have hcount := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
        (p := fun i ↦ e i < j+1)
      have hb := h j (Finset.mem_range.mp hj)
      simp only [not_lt, Nat.succ_le_iff, Finset.card_univ] at hcount
      simp only [Finset.sum_boole, Nat.cast_id]
      omega
    _ = ∑ i, ∑ j ∈ Finset.range J, if j < e i then 1 else 0 := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
      simp only [Finset.sum_boole, Nat.cast_id]
      exact (Finset.card_le_card (show _ ⊆ Finset.range (e i) from fun j hj ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)).trans_eq (Finset.card_range _)

/-- The deficit sum controls the determinant of the original matrix over a
DVR, including when it is singular. No compatibility between the factorizations
at different precisions is required. -/
theorem determinant_mem_of_precision {R ι : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R)
    (b : ℕ → ℕ) (J : ℕ) (h : ∀ j < J, columnApproximation (maximalIdeal R) A (j+1) (b (j+1))) :
    A.det ∈ (maximalIdeal R)^(∑ j ∈ Finset.range J, (Fintype.card ι - b (j+1))) := by
  classical
  by_cases hzero : A.det = 0
  · simp [hzero]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨L, Q, s, hL, hQ, hs⟩ := A.exists_mul_mul_eq_diagonal_of_preValuationRing
  have he := congrArg Matrix.det hs
  rw [det_mul, det_mul, det_diagonal] at he
  have hn : ∀ i, s i ≠ 0 := fun i hi ↦ (mul_ne_zero (mul_ne_zero hL.ne_zero hzero) hQ.ne_zero)
    (he.trans (Finset.prod_eq_zero (Finset.mem_univ i) hi))
  choose e u hu using fun i ↦ IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hn i) hϖ
  have hd := precisionDeficits_le e b J fun j hj ↦ smithPrecision_count ϖ hϖ e u _ _ (by
    rw [← funext hu, ← hs]
    exact columnApproximation_mul (h j hj) L Q)
  apply Ideal.pow_le_pow_right hd
  apply ((maximalIdeal R^∑ i, e i).unit_mul_mem_iff_mem hL).mp
  apply ((maximalIdeal R^∑ i, e i).mul_unit_mem_iff_mem hQ).mp
  rw [he, ← Finset.prod_pow_eq_pow_sum]
  apply Ideal.prod_mem_prod
  intro i _
  rw [hu i]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow
    (show ϖ ∈ maximalIdeal R from hϖ.maximalIdeal_eq ▸ Ideal.subset_span (Set.mem_singleton _)) _)

/-- Contraction from the DVR at a nonzero prime preserves the specified ideal
power. In particular, no scalar from a change of integral basis enters the
determinant on the original rows. -/
theorem originalDet_mem_of_precision {R ι : Type*} [CommRing R] [IsDedekindDomain R]
    [Fintype ι] [DecidableEq ι] (P : Ideal R) [P.IsPrime] (hp : P ≠ ⊥)
    (A : Matrix ι ι R) (b : ℕ → ℕ) (J : ℕ) (h : ∀ j < J, columnApproximation P A (j+1) (b (j+1))) :
    A.det ∈ P^(∑ j ∈ Finset.range J, (Fintype.card ι - b (j+1))) := by
  let S := Localization.AtPrime P
  let φ := algebraMap R S
  let : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hp
  let : IsDiscreteValuationRing S :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hp S
  rw [← IsLocalization.AtPrime.under_maximalIdeal_pow P S]
  rw [Ideal.under_def, Ideal.mem_comap, (algebraMap R S).map_det]
  apply determinant_mem_of_precision (A.map φ) b J
  intro j hj
  obtain ⟨U, V, hUV⟩ := h j hj
  refine ⟨U.map φ, V.map φ, fun i l ↦ ?_⟩
  have hm := Ideal.mem_map_of_mem φ (hUV i l)
  rwa [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal P S, map_sub,
    show φ ((U*V) i l) = (U.map φ * V.map φ) i l from
      congrFun (congrFun (Matrix.map_mul (f := φ) (L := U) (M := V)) i) l] at hm

/-- A common precision budget for each column selection proves inclusion of
the whole ideal of original maximal minors. -/
theorem monomialIdeal_of_precision {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : Ideal R) [P.IsPrime] (hp : P ≠ ⊥) {m n : ℕ} (x : Fin m → Vec R n) (t J : ℕ)
    (b : ℕ → ℕ) (h : ∀ (d : Fin m → Fin n → ℕ), (∀ l, ∑ s, d l s ≤ t) →
      ∀ j < J, columnApproximation P (of (fun i l ↦ ∏ s, x i s ^ d l s)) (j+1) (b (j+1))) :
    monomialIdeal x t ≤ P^(∑ j ∈ Finset.range J, (m - b (j+1))) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨d, hd, rfl⟩
  change (of (fun i l ↦ ∏ s, x i s ^ d l s)).det ∈ P^_
  simpa only [Fintype.card_fin] using originalDet_mem_of_precision P hp _ b J (h d hd)

end DimensionGrowth
