/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ChartProjection
public import DimensionGrowth.Statements.Lattices

/-! For a fixed incidence over the integers, the coordinate of any point in
a finite geometric fibre satisfies a nonzero specialized equation from a
fixed finite list in ℤ[t₁,…,tₚ][X]. Specializations may drop its degree. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped BigOperators

namespace DimensionGrowth

def incidenceFibre {k : Type*} [Field k] {p n : ℕ} (A U : List (Poly ℤ (p+n)))
    (t : Vec k p) : Set (Vec k n) :=
  {x | (∀ f ∈ A, eval₂ (Int.castRingHom k) (Fin.append t x) f = 0) ∧
    ∀ f ∈ U, eval₂ (Int.castRingHom k) (Fin.append t x) f ≠ 0}

/-- The list of integer parameter polynomials is fixed before t and k.
Only the selected coordinate must have finite image. The other coordinates
may range over arbitrary positive-dimensional families of witnesses. -/
theorem finiteCoordinate_eliminants {p n : ℕ} (A U : List (Poly ℤ (p+n))) (i : Fin n) :
    ∃ B : Finset (Polynomial (Poly ℤ p)), ∀ (k : Type) [Field k] [IsAlgClosed k]
      (t : Vec k p), ((fun x : Vec k n ↦ x i) '' incidenceFibre A U t).Finite →
      ∀ x ∈ incidenceFibre A U t,
        ∃ f ∈ B, f.map (eval₂Hom (Int.castRingHom k) t) ≠ 0 ∧
          (f.map (eval₂Hom (Int.castRingHom k) t)).eval (x i) = 0 := by
  classical
  let R := Poly ℤ p
  let Y := Polynomial R
  let vars : Fin (p+n) → MvPolynomial (Fin n) Y :=
    Fin.append (fun j ↦ C (Polynomial.C (X j))) X
  let lift := eval₂Hom (Int.castRingHom (MvPolynomial (Fin n) Y)) vars
  let eqs : Fin (A.length+1) → MvPolynomial (Fin n) Y :=
    Fin.cons (X i - C Polynomial.X) (fun j ↦ lift (A.get j))
  obtain ⟨T, hT⟩ := chart_elimination_over_parameters (lift U.prod) eqs
  refine ⟨T.biUnion (fun W ↦ Finset.univ.image W.g), ?_⟩
  intro k _ _ t hfin
  let φ := eval₂Hom (Int.castRingHom k) t
  let ev (z : k) := Polynomial.eval₂RingHom φ z
  have hlift (z : k) (x : Vec k n) :
      (eval₂Hom (ev z) x).comp lift = eval₂Hom (Int.castRingHom k) (Fin.append t x) := by
    ext j
    · simp
    · cases j using Fin.addCases <;> simp [lift, vars, ev, φ]
  have hspec (z : k) :
      z ∈ (fun x : Vec k n ↦ x i) '' incidenceFibre A U t ↔
        ∃ W ∈ T, (∀ j, ((W.g j).map φ).eval z = 0) ∧ (W.f.map φ).eval z ≠ 0 := by
    refine Iff.trans ?_ ((hT k (ev z)).trans ?_)
    · apply exists_congr
      intro x
      have he (f) : eval₂ (ev z) x (lift f) = eval₂ (Int.castRingHom k) (Fin.append t x) f :=
        DFunLike.congr_fun (hlift z x) f
      rw [Fin.forall_fin_succ]
      simp only [eqs, Fin.cons_zero, Fin.cons_succ, he]
      have hi : eval₂ (ev z) x (X i - C Polynomial.X) = x i - z := by
        change (eval₂Hom (ev z) x) _ = _
        simp [ev]
      rw [hi, sub_eq_zero]
      have hprod : eval₂ (Int.castRingHom k) (Fin.append t x) U.prod ≠ 0 ↔
          ∀ f ∈ U, eval₂ (Int.castRingHom k) (Fin.append t x) f ≠ 0 := by
        change eval₂Hom _ _ U.prod ≠ 0 ↔ _
        rw [map_list_prod, ne_eq, List.prod_eq_zero_iff]
        simp only [List.mem_map, not_exists, not_and, coe_eval₂Hom]
      rw [hprod]
      change ((_ ∧ _) ∧ x i = z) ↔ _
      constructor
      · rintro ⟨⟨hA, hU⟩, hz⟩
        exact ⟨⟨hz, fun j ↦ hA _ (A.get_mem j)⟩, hU⟩
      · rintro ⟨⟨hz, hA⟩, hU⟩
        refine ⟨⟨?_, hU⟩, hz⟩
        intro P hP
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hP
        exact hA j
    · simp only [Polynomial.eval_map]
      rfl
  intro x hx
  obtain ⟨W, hW, heq, hopen⟩ := (hspec (x i)).mp ⟨x, hx, rfl⟩
  have hf : W.f.map φ ≠ 0 := fun h ↦ hopen (by rw [h, Polynomial.eval_zero])
  have hnonzero : ∃ j, (W.g j).map φ ≠ 0 := by
    by_contra! hall
    have hcover := hfin.union (Polynomial.finite_setOfPred_isRoot hf)
    apply Set.infinite_univ (hcover.subset ?_)
    intro z _
    by_cases hz : (W.f.map φ).eval z = 0
    · exact Or.inr hz
    · exact Or.inl ((hspec z).mpr ⟨W, hW, fun j ↦ by rw [hall j, Polynomial.eval_zero], hz⟩)
  obtain ⟨j, hj⟩ := hnonzero
  exact ⟨W.g j, Finset.mem_biUnion.mpr ⟨W, hW, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩,
    hj, heq j⟩

/-- Every coordinate has an eliminant on a finite incidence fibre. -/
theorem finiteFibre_coordinate_eliminants {p n : ℕ} (A U : List (Poly ℤ (p+n))) (i : Fin n) :
    ∃ B : Finset (Polynomial (Poly ℤ p)), ∀ (k : Type) [Field k] [IsAlgClosed k]
      (t : Vec k p), (incidenceFibre A U t).Finite → ∀ x ∈ incidenceFibre A U t,
        ∃ f ∈ B, f.map (eval₂Hom (Int.castRingHom k) t) ≠ 0 ∧
          (f.map (eval₂Hom (Int.castRingHom k) t)).eval (x i) = 0 := by
  obtain ⟨B,test⟩ := finiteCoordinate_eliminants A U i
  exact ⟨B,fun k _ _ t finite ↦ test k t (finite.image _)⟩

end DimensionGrowth
