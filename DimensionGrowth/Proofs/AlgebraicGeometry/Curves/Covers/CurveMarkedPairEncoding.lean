/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveMarkedPredicates

/-! Testing two bounded ordered divisors in one coordinate vector, including
the fixed degree tags, the unused slots, and the case of degree zero. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.CurveMarkedPredicates
open CurveOrderedDivisor

variable {k X : Type} [Field k] [IsAlgClosed k] {n : ℕ} (o : X) (M : ℕ)
local notation "Y" => {x : X // x ≠ o}
local notation "N" => (M+1)+M*n
variable (point : {x : X // x ≠ o} → Vec k n)

private def row {M n : ℕ} (i : Fin M) (j : Fin n) : Fin ((M+1)+M*n) :=
  (finProdFinEquiv (i,j)).natAdd (M+1)

private def activeRow {M n : ℕ} (d : Fin (M+1)) (i : Fin d.val) (j : Fin n) : Fin ((M+1)+M*n) :=
  row (⟨i.val, by omega⟩ : Fin M) j

private def shape (d : Fin (M+1)) (v : Vec k N) : Prop :=
  (∀ j : Fin (M+1), v (j.castAdd (M*n)) = if j = d then 1 else 0) ∧
    ∀ i : {s : Fin M // d.val ≤ s.val}, ∀ j : Fin n, v (row i.val j) = 0

private theorem shape_cut (d : Fin (M+1)) : Cut (shape (k := k) (n := n) M d) := by
  apply Cut.and
  · apply Cut.all
    intro j
    apply (Cut.zero (MvPolynomial.X (j.castAdd (M*n)) - C (if j = d then 1 else 0 : k))).congr
    intro v
    change eval v (MvPolynomial.X _ - C _) = 0 ↔ _
    rw [map_sub, eval_X, eval_C, sub_eq_zero]
  · apply Cut.all
    intro i
    apply Cut.all
    intro j
    simpa using Cut.zero (k := k) (X (row i.val j))

omit [IsAlgClosed k] in
private theorem encode_eq_iff_rows (d : Fin (M+1)) (y : Fin d.val → Y) (v : Vec k N) :
    encode o M point ⟨d,y⟩ = v ↔ shape M d v ∧ ∀ i j, v (activeRow d i j) = point (y i) j := by
  constructor
  · rintro rfl
    exact ⟨⟨fun j ↦ encode_tag ..,fun i j ↦ by simp [row,not_lt.mpr i.property]⟩,
      fun i j ↦ by simp [activeRow,row,i.isLt]⟩
  · rintro ⟨⟨tag, pad⟩, values⟩
    funext t
    refine Fin.addCases (fun j ↦ (encode_tag ..).trans (tag j).symm) (fun z ↦ ?_) t
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective z
    by_cases h : i.val < d.val
    · simpa [activeRow,row,h] using (values ⟨i.val,h⟩ j).symm
    · simpa [row,h] using (pad ⟨i,le_of_not_gt h⟩ j).symm

/-- A constructible test on two ordered lists gives a constructible set of
encoded divisor pairs. No injectivity of the affine chart map is required. -/
theorem encodedPair_cut (chart : Cut (fun v : Vec k n ↦ v ∈ Set.range point))
    (d e : Fin (M+1)) {H : (Fin d.val ⊕ Fin e.val → Y) → Prop} (test : Test point H) :
    Cut (fun v : Vec k (N+N) ↦ ∃ y : Fin d.val ⊕ Fin e.val → Y, H y ∧
      encode o M point ⟨d,y ∘ Sum.inl⟩ = front v ∧ encode o M point ⟨e,y ∘ Sum.inr⟩ = back v) := by
  let rows : Fin d.val ⊕ Fin e.val → Fin n → Fin (N+N) := Sum.elim
    (fun i j ↦ (activeRow d i j).castAdd N) (fun i j ↦ (activeRow e i j).natAdd N)
  obtain ⟨Q, cutQ, spec⟩ := test (N+N) rows
  have valid := Cut.all (fun i ↦ chart.coords (rows i))
  have tags := ((shape_cut (k := k) (n := n) M d).coords (Fin.castAdd N)).and
    ((shape_cut (k := k) (n := n) M e).coords (Fin.natAdd N))
  apply ((cutQ.and valid).and tags).congr
  intro v
  constructor
  · rintro ⟨⟨inQ, each⟩, hd, he⟩
    choose y hy using each
    have value (i) (j) : v (rows i j) = point (y i) j := (congrFun (hy i) j).symm
    exact ⟨y, (spec v y value).mp inQ,
      (encode_eq_iff_rows o M point ..).mpr ⟨hd,fun i ↦ value (Sum.inl i)⟩,
      (encode_eq_iff_rows o M point ..).mpr ⟨he,fun i ↦ value (Sum.inr i)⟩⟩
  · rintro ⟨y, hy, left, right⟩
    obtain ⟨hd, hv⟩ := (encode_eq_iff_rows o M point ..).mp left
    obtain ⟨he, hw⟩ := (encode_eq_iff_rows o M point ..).mp right
    have value (i) (j) : v (rows i j) = point (y i) j := by
      cases i with
      | inl i => exact hv i j
      | inr i => exact hw i j
    exact ⟨⟨(spec v y value).mpr hy,fun i ↦ ⟨y i,funext fun j ↦ (value i j).symm⟩⟩,hd,he⟩

end DimensionGrowth.CurveMarkedPredicates
