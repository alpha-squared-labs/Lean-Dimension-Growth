/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveCount
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The moment argument for removing singularities in Hooley's projective
estimate. Matera, Pérez and Privitelli, J. Number Theory 158 (2016),
Lemma 4.2 (author version). The sections range over all tuples of linear
forms, including dependent tuples and the zero tuple. -/

@[expose] public noncomputable section
open scoped Classical
open Projectivization
namespace DimensionGrowth.Marmon

variable {k : Type} [Field k] [Fintype k] {n t : ℕ}

private def evaluation (p : Point k n) : (Fin t → Vec k n) →+ Vec k t where
  toFun A j := dot p.rep (A j)
  map_zero' := by ext j; simp [dot]
  map_add' A B := by ext j; simp [dot, mul_add, Finset.sum_add_distrib]

omit [Fintype k] in
private theorem evaluation_onto (p : Point k n) : Function.Surjective (evaluation (t := t) p) := by
  obtain ⟨l, hl⟩ : ∃ l, p.rep l ≠ 0 := by simpa [funext_iff] using p.rep_ne_zero
  intro w
  refine ⟨fun j ↦ Pi.single l ((w j) / p.rep l), funext fun j ↦ ?_⟩
  change (∑ i, p.rep i * (Pi.single l (w j / p.rep l) : Vec k n) i) = w j
  simp [Pi.single_apply, mul_ite]
  field_simp

omit [Fintype k] in
private theorem evaluation_pair_onto {p q : Point k n} (ne : p ≠ q) :
    Function.Surjective ((evaluation (t := t) p).prod (evaluation q)) := by
  let M : Matrix (Fin 2) (Fin n) k := ![p.rep,q.rep]
  have ind : LinearIndependent k M.row := linearIndependent_pair_iff_ne.mpr ne
  intro ⟨a,b⟩
  choose A hA using fun j ↦ ind.mulVec_surjective (![a j,b j] : Vec k 2)
  exact ⟨A, Prod.ext (funext fun j ↦ congrFun (hA j) 0) (funext fun j ↦ congrFun (hA j) 1)⟩

private def kernelIndicator {A B : Type*} [AddGroup A] [AddGroup B] (f : A →+ B) (a : A) : ℝ :=
  if f a = 0 then 1 else 0

private theorem kernel_count {A B : Type*} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B]
    (f : A →+ B) (onto : Function.Surjective f) :
    (Fintype.card B : ℝ) * (∑ a : A, kernelIndicator f a) = Fintype.card A := by
  classical
  have h : Nat.card {a : A // f a = 0} * Nat.card B = Nat.card A :=
    AddSubgroup.card_ker_mul_card_of_surjective (f := f) onto
  simp only [kernelIndicator, Finset.sum_boole]
  rw [← Fintype.card_subtype, mul_comm]
  exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using h :
    Fintype.card {a : A // f a = 0} * Fintype.card B = Fintype.card A)

/-- Number of original projective points in the common zero locus of
the rows of the given matrix. -/
def sectionCard (S : Finset (Point k n)) (A : Fin t → Vec k n) : ℕ :=
  (S.filter fun p ↦ ∀ j, dot p.rep (A j) = 0).card

/-- Exact second moment over a finite field of arbitrary characteristic.
Distinct projective points impose independent conditions on every row. -/
theorem projective_section_secondMoment (S : Finset (Point k n)) (t : ℕ) :
    ∑ A : Fin t → Vec k n, ((S.card : ℝ) - residueSize k^t * sectionCard S A)^2 =
      (Fintype.card (Fin t → Vec k n) : ℝ) * S.card * (residueSize k^t - 1) := by
  classical
  let V := Fin t → Vec k n
  let N : ℝ := Fintype.card V
  let Q : ℝ := Fintype.card (Vec k t)
  let I (p : Point k n) (A : V) : ℝ := kernelIndicator (evaluation p) A
  let c (p : Point k n) (A : V) : ℝ := 1 - Q * I p A
  have qeq : Q = residueSize k^t := by simp [Q, Vec, residueSize]
  have singles (p : Point k n) : Q * (∑ A : V, I p A) = N :=
    kernel_count (evaluation (t := t) p) (evaluation_onto p)
  have pairs (p q : Point k n) (ne : p ≠ q) :
      (Q*Q) * (∑ A : V, I p A * I q A) = N := by
    have eq (A : V) : I p A * I q A = kernelIndicator ((evaluation p).prod (evaluation q)) A := by
      by_cases hp : evaluation p A = 0 <;> by_cases hq : evaluation q A = 0 <;>
        simp [I, kernelIndicator, Prod.ext_iff, hp, hq]
    simpa only [eq, Fintype.card_prod, Nat.cast_mul, Q, N] using
      kernel_count _ (evaluation_pair_onto (t := t) ne)
  have kernel (p q : Point k n) :
      (∑ A : V, c p A * c q A) = if p=q then N*(Q-1) else 0 := by
    have expand (A : V) : c p A * c q A = 1 - Q*I p A - Q*I q A + (Q*Q)*(I p A*I q A) := by
      dsimp only [c]; ring
    simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, singles, ← show (Fintype.card V : ℝ) = N from rfl]
    by_cases same : p = q
    · subst q
      have idem (A : V) : I p A * I p A = I p A := by dsimp [I, kernelIndicator]; split <;> norm_num
      simp only [ite_true, idem, mul_assoc, singles]
      dsimp only [N]; ring
    · simp only [same, ite_false, pairs _ _ same]
      dsimp only [N]; ring
  have section_eq (A : V) : (sectionCard S A : ℝ) = ∑ p ∈ S, I p A := by
    rw [sectionCard, Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro p hp
    have iff : evaluation p A = 0 ↔ ∀ j, dot p.rep (A j) = 0 := funext_iff
    by_cases van : evaluation p A = 0
    · simp [I, kernelIndicator, van, iff.mp van]
    · simp [I, kernelIndicator, van, mt iff.mpr van]
  have centered (A : V) : (S.card : ℝ) - Q * sectionCard S A = ∑ p ∈ S, c p A := by
    simp [c, Finset.sum_sub_distrib, ← Finset.mul_sum, section_eq]
  rw [← qeq]
  simp_rw [centered, pow_two, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ p ∈ S, ∑ q ∈ S, ∑ A : V, c p A * c q A := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
    _ = _ := by
      simp [kernel, N, V, Vec, Finset.sum_ite_eq, mul_assoc, mul_left_comm]

/-- Inside any prescribed collection containing at least half the
matrices there is a section with the second-moment discrepancy bound.
In Hooley's argument the prescribed collection consists of smooth sections. -/
theorem exists_section_of_half (S : Finset (Point k n)) (good : Finset (Fin t → Vec k n))
    (density : Fintype.card (Fin t → Vec k n) ≤ 2*good.card) :
    ∃ A ∈ good, ((S.card : ℝ)-residueSize k^t * sectionCard S A)^2 ≤
      2*S.card*(residueSize k^t-1) := by
  classical
  let V := Fin t → Vec k n
  let E (A : V) := ((S.card : ℝ)-residueSize k^t * sectionCard S A)^2
  let M := (S.card : ℝ)*(residueSize k^t-1)
  have q : 1 ≤ residueSize k := by
    change (1 : ℝ) ≤ (Fintype.card k : ℝ)
    exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := k))
  have pos : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (one_le_pow₀ q))
  have bound : (Fintype.card V : ℝ)*M ≤ (2*(good.card : ℝ))*M :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast density) pos
  have nonempty : good.Nonempty := Finset.card_pos.mp (by
    have : 0 < Fintype.card V := Fintype.card_pos
    change Fintype.card V ≤ 2*good.card at density
    omega)
  by_contra! bad
  have lt : (∑ _A ∈ good, 2*M) < ∑ A ∈ good, E A :=
    Finset.sum_lt_sum_of_nonempty nonempty (fun A hA ↦ by simpa [E,M,mul_assoc] using bad A hA)
  have le : (∑ A ∈ good, E A) ≤ ∑ A : V, E A :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good) (fun _ _ _ ↦ sq_nonneg _)
  have total : (∑ A : V, E A) = (Fintype.card V : ℝ)*M := by
    simpa only [E, M, mul_assoc] using projective_section_secondMoment S t
  simp only [Finset.sum_const, nsmul_eq_mul] at lt
  linarith [lt.trans_le (le.trans_eq total)]

end DimensionGrowth.Marmon
