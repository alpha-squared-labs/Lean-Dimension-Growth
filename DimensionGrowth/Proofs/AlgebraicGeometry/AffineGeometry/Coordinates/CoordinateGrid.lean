/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.Grid

/-! Counting on the original coordinate grid by projecting fibres.
If every selection of m coordinates satisfies a polynomial relation, a fibre
with more points than the degree forces a relation on m − 1 coordinates. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped BigOperators

namespace DimensionGrowth

/-- Each selection of m original coordinates obeys a nonzero relation of total
degree at most D. Selections may repeat coordinates. -/
def coordinateRelations {k : Type*} [Field k] {n : ℕ} (S : Set (Vec k n)) (m D : ℕ) : Prop :=
  ∀ a : Fin m → Fin n, ∃ P : Poly k m, P ≠ 0 ∧ P.totalDegree ≤ D ∧
    ∀ x ∈ S, eval (x ∘ a) P = 0

/-- Above a tail with more than D different first coordinates a degree-D
relation vanishes as an entire univariate polynomial. Its leading coefficient
before specialization gives a nonzero relation on the selected tail coordinates. -/
theorem coordinateRelations_large_fibres {k : Type*} [Field k] {n m D : ℕ}
    (S : Set (Vec k (n+1))) (F : Vec k n → Finset k)
    (hF : ∀ y t, t ∈ F y → Fin.cons t y ∈ S) (H : coordinateRelations S (m+1) D) :
    coordinateRelations {y | D < (F y).card} m D := by
  classical
  intro a
  obtain ⟨P, hp, hd, hv⟩ := H (Fin.cons 0 (Fin.succ ∘ a))
  let Q := finSuccEquiv k m P
  have hQ : Q ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv k m).injective).mpr hp
  have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  have hdeg := totalDegree_coeff_finSuccEquiv_add_le P Q.natDegree hlc
  refine ⟨Q.leadingCoeff, hlc, (Nat.le_add_right _ _).trans (hdeg.trans hd), ?_⟩
  intro y hy
  let q := Q.map (eval (y ∘ a))
  have hzero : q = 0 := by
    by_contra hne
    have hroots : (F y).card ≤ q.natDegree := by
      apply Polynomial.card_le_degree_of_subset_roots
      intro t ht
      apply (Polynomial.mem_roots hne).mpr
      change q.eval t = 0
      rw [← eval_eq_eval_mv_eval']
      have hs : Fin.cons t y ∘ Fin.cons 0 (Fin.succ ∘ a) = Fin.cons t (y ∘ a) := by
        funext j
        cases j using Fin.cases <;> simp [Function.comp_def]
      exact hs ▸ hv _ (hF y t ht)
    have hqdeg : q.natDegree ≤ D := (Polynomial.natDegree_map_le ..).trans
      (by simpa only [Q, natDegree_finSuccEquiv] using (degreeOf_le_totalDegree P 0).trans hd)
    exact (Nat.not_lt_of_ge (hroots.trans hqdeg)) hy
  change eval (y ∘ a) (Q.coeff Q.natDegree) = 0
  rw [← Polynomial.coeff_map, show Q.map (eval (y ∘ a)) = 0 from hzero, Polynomial.coeff_zero]

private theorem empty_of_no_coordinates {k : Type*} [Field k] {n D : ℕ} {S : Set (Vec k n)}
    (H : coordinateRelations S 0 D) : S = ∅ := by
  obtain ⟨p, hp, _, hv⟩ := H Fin.elim0
  rw [p.eq_C_of_isEmpty] at hp hv
  exact Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ (C_ne_zero.mp hp) (by simpa using hv x hx)

/-- If relations of degree at most D exist on all e+1 coordinate projections,
the original grid of side at most L contains at most (D+1)^n L^e points. -/
theorem card_le_of_coordinateRelations {k : Type*} [Field k] {n e D L : ℕ}
    (T : Finset (Vec k n)) (G : Fin n → Finset k) (hL : 1 ≤ L)
    (hG : ∀ i, (G i).card ≤ L) (hg : ∀ x ∈ T, ∀ i, x i ∈ G i)
    (H : coordinateRelations (T : Set (Vec k n)) (e+1) D) : T.card ≤ (D+1)^n * L^e := by
  classical
  induction n generalizing e with
  | zero =>
    have h : T.card ≤ 1 := Finset.card_le_one_iff.mpr fun _ _ ↦ Subsingleton.elim ..
    simpa using h.trans (one_le_pow₀ hL : 1 ≤ L^e)
  | succ n ih =>
    let tail (x : Vec k (n+1)) : Vec k n := fun i ↦ x i.succ
    let U := T.image tail
    let F (y : Vec k n) := (G 0).filter (fun t ↦ Fin.cons t y ∈ T)
    let V := U.filter (fun y ↦ D < (F y).card)
    have hu : ∀ y ∈ U, ∀ i, y i ∈ G i.succ := by
      intro y hy i
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact hg x hx _
    have hU : coordinateRelations (U : Set (Vec k n)) (e+1) D := by
      intro a
      obtain ⟨P, hp, hd, hz⟩ := H (Fin.succ ∘ a)
      refine ⟨P, hp, hd, fun y hy ↦ ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact hz x hx
    have hsmall := ih U (fun i ↦ G i.succ) (fun i ↦ hG _) hu hU
    have hlarge : coordinateRelations (V : Set (Vec k n)) e D := by
      have h := coordinateRelations_large_fibres (T : Set (Vec k (n+1))) F
        (fun _ _ ht ↦ (Finset.mem_filter.mp ht).2) H
      intro a
      obtain ⟨P, hp, hd, hz⟩ := h a
      exact ⟨P, hp, hd, fun y hy ↦ hz y (Finset.mem_filter.mp hy).2⟩
    have hvbound : V.card * L ≤ (D+1)^n * L^e := by
      cases e with
      | zero =>
        have hempty : V = ∅ := Finset.coe_eq_empty.mp (empty_of_no_coordinates hlarge)
        simp [hempty]
      | succ e =>
        have hV := ih V (fun i ↦ G i.succ) (fun i ↦ hG _) (fun y hy ↦ hu y
          (Finset.mem_filter.mp hy).1) hlarge
        simpa [pow_succ L, Nat.mul_assoc] using Nat.mul_le_mul_right L hV
    have hfib (y : Vec k n) : (T.filter (fun x ↦ tail x = y)).card ≤ (F y).card := by
      apply Finset.card_le_card_of_injOn (fun x ↦ x 0)
      · intro x hx
        obtain ⟨hx, hy⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hg x hx 0, by simpa [← hy, tail, ← Fin.tail_def] using hx⟩
      · intro x hx z hz he
        have ht := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hz).2.symm
        exact funext (Fin.cases he (congrFun ht))
    calc
      T.card = ∑ y ∈ U, (T.filter (fun x ↦ tail x = y)).card := Finset.card_eq_sum_card_image tail T
      _ ≤ ∑ y ∈ U, (F y).card := Finset.sum_le_sum fun y _ ↦ hfib y
      _ ≤ ∑ y ∈ U, (D + if D < (F y).card then L else 0) := by
        apply Finset.sum_le_sum
        intro y _
        split_ifs with h
        · exact (Finset.card_le_card (Finset.filter_subset ..)).trans ((hG 0).trans (Nat.le_add_left ..))
        · omega
      _ = U.card * D + V.card * L := by simp [Finset.sum_add_distrib, Finset.sum_ite, V]
      _ ≤ ((D+1)^n * L^e) * D + (D+1)^n * L^e := Nat.add_le_add (Nat.mul_le_mul_right D hsmall) hvbound
      _ = (D+1)^(n+1) * L^e := by ring

end DimensionGrowth
