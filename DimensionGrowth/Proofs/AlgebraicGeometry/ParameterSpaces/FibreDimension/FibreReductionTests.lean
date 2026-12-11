/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ChartProjection
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Polynomial.Roots

/-! Coefficient tests preserving emptiness and finiteness of the
geometric fibres of a fixed system, across changes of characteristic.
The tests are chosen over the parameter ring before either field. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {R : Type} [CommRing R] {n s : ℕ}

/-- Solubility of one chart is determined by a finite vanishing pattern
in its parameter ring. -/
theorem chartSolubility_tests (u : Poly R n) (G : Fin s → Poly R n) :
    ∃ H : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ a ∈ H, φ a = 0 ↔ ψ a = 0) →
      ((∃ x : Vec k n, (∀ j, eval₂ φ x (G j) = 0) ∧ eval₂ φ x u ≠ 0) ↔
       ∃ x : Vec l n, (∀ j, eval₂ ψ x (G j) = 0) ∧ eval₂ ψ x u ≠ 0) := by
  obtain ⟨T,hT⟩ := chart_elimination_over_parameters u G
  let elems (W : PrimeSpectrum.BasicConstructibleSetData R) := insert W.f (Finset.univ.image W.g)
  refine ⟨T.biUnion elems,?_⟩
  intro k l _ _ _ _ φ ψ same
  rw [hT k φ,hT l ψ]
  apply exists_congr
  intro W
  apply and_congr_right
  intro hW
  have tests (a) (ha : a ∈ elems W) := same a (Finset.mem_biUnion.mpr ⟨W,hW,ha⟩)
  exact and_congr (forall_congr' fun j ↦ tests _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ j)))) (not_congr (tests _ (Finset.mem_insert_self ..)))

private theorem coordinateCharts (G : Fin s → Poly R n) (i : Fin n) :
    ∃ T : PrimeSpectrum.ConstructibleSetData (Polynomial R),
      ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : R →+* k) (z : k),
      (∃ x : Vec k n, (∀ j, eval₂ φ x (G j) = 0) ∧ x i = z) ↔
        ∃ W ∈ T, (∀ j, ((W.g j).map φ).eval z = 0) ∧ (W.f.map φ).eval z ≠ 0 := by
  let eqs : Fin (s+1) → Poly (Polynomial R) n :=
    Fin.cons (X i - C Polynomial.X) (fun j ↦ map Polynomial.C (G j))
  obtain ⟨T,proj⟩ := chart_elimination_over_parameters (1 : Poly (Polynomial R) n) eqs
  refine ⟨T,?_⟩
  intro k _ _ φ z
  let ev := Polynomial.eval₂RingHom φ z
  refine Iff.trans ?_ ((proj k ev).trans ?_)
  swap
  · simp only [Polynomial.eval_map]; rfl
  apply exists_congr
  intro x
  rw [Fin.forall_fin_succ]
  have coord : eval₂ ev x (X i-C Polynomial.X) = x i-z := by change (eval₂Hom ev x) _ = _; simp [ev]
  simp only [eqs,Fin.cons_zero,Fin.cons_succ,coord,sub_eq_zero,eval₂_map,ev,
    Polynomial.eval₂RingHom_comp_C,eval₂_one,and_comm]
  exact ⟨fun h ↦ ⟨one_ne_zero,h⟩,And.right⟩

private theorem polynomialMap_zeroTests (P : Polynomial R) {k l : Type} [Field k] [Field l]
    (φ : R →+* k) (ψ : R →+* l)
    (same : ∀ a ∈ P.support.image P.coeff, φ a = 0 ↔ ψ a = 0) : P.map φ = 0 ↔ P.map ψ = 0 := by
  have per (i : ℕ) : φ (P.coeff i) = 0 ↔ ψ (P.coeff i) = 0 := by
    by_cases h : i ∈ P.support
    · exact same _ (Finset.mem_image_of_mem _ h)
    · simp [Polynomial.notMem_support_iff.mp h]
  constructor
  · intro h
    ext i
    simpa using (per i).mp (by simpa using congrArg (fun Q : Polynomial k ↦ Q.coeff i) h)
  · intro h
    ext i
    simpa using (per i).mpr (by simpa using congrArg (fun Q : Polynomial l ↦ Q.coeff i) h)

/-- To preserve a finite geometric fibre it suffices to preserve which
univariate equations in each projected chart vanish identically. -/
theorem finiteFibre_reductionTests (G : Fin s → Poly R n) :
    ∃ H : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ a ∈ H, φ a = 0 ↔ ψ a = 0) →
      {x : Vec k n | ∀ j, eval₂ φ x (G j) = 0}.Finite →
      {x : Vec l n | ∀ j, eval₂ ψ x (G j) = 0}.Finite := by
  choose T projection using coordinateCharts G
  let polys (W : PrimeSpectrum.BasicConstructibleSetData (Polynomial R)) := insert W.f (Finset.univ.image W.g)
  let coeffs (P : Polynomial R) := P.support.image P.coeff
  let H (i) := (T i).biUnion (fun W ↦ (polys W).biUnion coeffs)
  refine ⟨Finset.univ.biUnion H,?_⟩
  intro k l _ _ _ _ φ ψ same finite
  let S := {x : Vec l n | ∀ j, eval₂ ψ x (G j) = 0}
  have coords (i : Fin n) : ((fun x : Vec l n ↦ x i) '' S).Finite := by
    let V (W : ↥(T i)) := {z : l | (∀ j, ((W.val.g j).map ψ).eval z = 0) ∧ (W.val.f.map ψ).eval z ≠ 0}
    have each (W : ↥(T i)) : (V W).Finite := by
      have agree (P) (hp : P ∈ polys W.val) : P.map φ = 0 ↔ P.map ψ = 0 := by
        apply polynomialMap_zeroTests _ _ _
        intro a ha
        exact same _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,Finset.mem_biUnion.mpr
          ⟨W.val,W.property,Finset.mem_biUnion.mpr ⟨P,hp,ha⟩⟩⟩)
      by_cases zero : W.val.f.map φ = 0
      · have empty : V W = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hz.2
          (by rw [(agree _ (Finset.mem_insert_self ..)).mp zero,Polynomial.eval_zero])
        rw [empty]; exact Set.finite_empty
      have nonzero : ∃ j, (W.val.g j).map φ ≠ 0 := by
        by_contra! all
        have cover := (finite.image (fun x : Vec k n ↦ x i)).union (Polynomial.finite_setOfPred_isRoot zero)
        apply Set.infinite_univ (cover.subset ?_)
        intro z _
        by_cases root : (W.val.f.map φ).eval z = 0
        · exact Or.inr root
        · exact Or.inl ((projection i k φ z).mpr ⟨W.val,W.property,
            fun j ↦ by rw [all j,Polynomial.eval_zero],root⟩)
      obtain ⟨j,hj⟩ := nonzero
      have persists := (not_congr (agree _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))))).mp hj
      exact (Polynomial.finite_setOfPred_isRoot persists).subset (fun z hz ↦ hz.1 j)
    refine (Set.finite_iUnion each).subset ?_
    rintro z ⟨x,hx,rfl⟩
    obtain ⟨W,hW,eq,nz⟩ := (projection i l ψ (x i)).mp ⟨x,hx,rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨W,hW⟩,eq,nz⟩
  exact (Set.Finite.pi' coords).subset (fun x hx i ↦ ⟨x,hx,rfl⟩)

end DimensionGrowth
