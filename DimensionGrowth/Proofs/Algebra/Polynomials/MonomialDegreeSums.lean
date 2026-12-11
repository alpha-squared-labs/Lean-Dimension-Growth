/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.EvaluationMinorIdeals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finsupp.MonomialOrder.DegLex

/-! The degree sum and the constant-term minor in complementary monomial
bases. These retain the exact coefficient of the logarithmic box size. -/

public noncomputable section
open MvPolynomial Matrix MonomialOrder
open scoped BigOperators Classical
namespace DimensionGrowth

theorem affineTerms_degreeSum (n t : ℕ) :
    (∑ d : AffineTerms n t, d.val.degree) = n*(t+n).choose (n+1) := by
  let T := jetExponents n (t+1)
  have sz (b : ℕ) : (jetExponents n (b+1)).card = (b+n).choose n := by
    simpa only [AffineTerms,Fintype.card_coe] using card_affineTerms n b
  have fibre (b : ℕ) (hb : b ∈ Finset.range t) : T.filter (fun d ↦ d.degree ≤ b) = jetExponents n (b+1) := by
    ext d
    simp only [T,Finset.mem_filter,mem_jetExponents,Nat.lt_succ_iff]
    have := Finset.mem_range.mp hb
    omega
  have cost : (∑ d ∈ T, (t-d.degree)) = (t+n).choose (n+1) := calc
    _ = ∑ d ∈ T, ∑ b ∈ Finset.range t, if d.degree ≤ b then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_boole]
      have eq : (Finset.range t).filter (fun b ↦ d.degree ≤ b) = Finset.Ico d.degree t := by ext; simp [and_comm]
      simp only [eq,Nat.card_Ico,Nat.cast_id]
    _ = ∑ b ∈ Finset.range t, (b+n).choose n := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b hb
      simp only [Finset.sum_boole,fibre b hb,sz,Nat.cast_id]
    _ = _ := by
      cases t with
      | zero => simp
      | succ t => simpa only [Nat.succ_add] using Nat.sum_range_add_choose t n
  have both : (∑ d ∈ T, d.degree) + (∑ d ∈ T, (t-d.degree)) = T.card*t := by
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl (fun d hd ↦ Nat.add_sub_of_le (Nat.le_of_lt_succ
      (mem_jetExponents.mp hd)))).trans (by simp [T])
  have bins := Nat.choose_succ_right_eq (t+n) n
  rw [Nat.add_sub_cancel] at bins
  rw [cost,show T.card = (t+n).choose n from sz t,← bins,Nat.mul_add_one] at both
  rw [Finset.sum_coe_sort _ Finsupp.degree]
  change (∑ d ∈ T, d.degree) = _
  exact (Nat.add_right_cancel both).trans (Nat.mul_comm ..)

/-- The columns complementary to all monomials of degree at most h
carry exactly the difference of the two degree sums. -/
theorem affineTerms_complement (n h e m : ℕ)
    (dim : m+Fintype.card (AffineTerms n h) = Fintype.card (AffineTerms n (h+e))) :
    ∃ a : Fin m ⊕ AffineTerms n h ≃ AffineTerms n (h+e),
      (∀ j, (a (.inr j)).val = j.val) ∧
      (∑ i, (a (.inl i)).val.degree) + n*(h+n).choose (n+1) = n*(h+e+n).choose (n+1) := by
  let f (j : AffineTerms n h) : AffineTerms n (h+e) :=
    ⟨j.val,mem_jetExponents.mpr (by have := mem_jetExponents.mp j.property; omega)⟩
  let b : Fin m ⊕ AffineTerms n h ≃ AffineTerms n (h+e) := Fintype.equivOfCardEq (by simpa using dim)
  obtain ⟨σ,spec⟩ := Equiv.Perm.exists_extending_pair (b ∘ Sum.inr) f
    (b.injective.comp Sum.inr_injective) (fun i j eq ↦ Subtype.ext
      (congrArg (fun a : AffineTerms n (h+e) ↦ a.val) eq))
  let a := b.trans σ
  have low (j : AffineTerms n h) : (a (.inr j)).val = j.val := congrArg Subtype.val (spec j)
  refine ⟨a,low,?_⟩
  have sums := a.sum_comp (fun i ↦ i.val.degree)
  simpa only [Fintype.sum_sum_type,low,affineTerms_degreeSum] using sums

/-- In the low-degree columns multiplication is triangular with constant
diagonal, also when the constant coefficient vanishes. -/
theorem filteredMultiplication_constantMinor {R : Type} [CommRing R] {n h e : ℕ} (g : Poly R n)
    (f : AffineTerms n h → AffineTerms n (h+e)) (low : ∀ j, (f j).val = j.val) :
    rowMinor (filteredMultiplication g h e) f = g.coeff 0 ^ Fintype.card (AffineTerms n h) := by
  let O : MonomialOrder (Fin n) := degLex
  let ord := fun j : AffineTerms n h ↦ O.toSyn j.val
  let o : LinearOrder (AffineTerms n h) := LinearOrder.lift' ord (O.toSyn.injective.comp Subtype.val_injective)
  let A := (filteredMultiplication g h e).submatrix id f
  have tri : @Matrix.IsUpperTriangular _ _ _ o.toLT A := by
    intro i j smaller
    have no : ¬ i.val ≤ j.val := fun inc ↦ (not_le_of_gt (show ord j < ord i from smaller)) (O.toSyn_monotone inc)
    change (monomial i.val 1*g).coeff (f j).val = 0
    rw [low,coeff_monomial_mul']; simp [no]
  have diag (i : AffineTerms n h) : A i i = g.coeff 0 := by
    change (monomial i.val 1*g).coeff (f i).val = _
    simp [low,coeff_monomial_mul']
  change A.det = _
  rw [det_of_isUpperTriangular tri]
  simp [diag]

end DimensionGrowth
