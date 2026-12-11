/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedEquations
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! Effective degree of the coordinate function field over an independent
coordinate projection. The same elimination bound works for all top
components of the original set. -/

@[expose] public noncomputable section
open scoped Classical IntermediateField
open Module MvPolynomial IntermediateField
namespace DimensionGrowth

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {n r d : ℕ}

/-- Every other coordinate at the generic point satisfies a nonzero
univariate equation of bounded degree over the independent coordinates.
The equation may be chosen on the original set before passing to the
component. -/
theorem fourierCoordinate_minpoly_bound (S : Set (Vec k n)) (relations : coordinateRelations S (r+1) d)
    (x : Fin n → F) (vanish : ∀ g ∈ vanishingIdeal k S, aeval x g=0)
    (a : Fin r → Fin n) (ind : AlgebraicIndependent k (x ∘ a)) (j : Fin n) :
    let B := IntermediateField.adjoin k (Set.range (x ∘ a))
    IsIntegral B (x j) ∧ (minpoly B (x j)).natDegree ≤ d := by
  intro B
  let y (i : Fin r) : B := ⟨x (a i),IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
  let g : Poly k r →ₐ[k] B := aeval y
  have comp : B.val.comp g = aeval (x ∘ a) := by ext i; simp [g,y]
  have inject : Function.Injective g := fun u v eq ↦ ind (by
    rw [← comp]
    exact congrArg B.val eq)
  obtain ⟨P,nz,deg,zero⟩ := relations (Fin.cons j a)
  let Q := ((finSuccEquiv k r P).map g.toRingHom)
  have qnz : Q ≠ 0 := (Polynomial.map_ne_zero_iff inject).mpr ((finSuccEquiv k r).injective.ne nz)
  have restrict : x ∘ Fin.cons j a = Fin.cons (x j) (x ∘ a) := by
    funext t
    cases t using Fin.cases <;> simp [Function.comp_def]
  have hP : aeval (Fin.cons (x j) (x ∘ a)) P=0 := by
    rw [← restrict,← aeval_rename]
    apply vanish
    intro v hv
    exact (eval_rename ..).trans (zero v hv)
  let result := ((Polynomial.aeval (R:=B) (x j)).restrictScalars k).comp
    ((Polynomial.mapAlgHom g).comp (finSuccEquiv k r).toAlgHom)
  have eq : result = aeval (Fin.cons (x j) (x ∘ a)) := by
    ext i
    cases i using Fin.cases <;>
      simp [result,finSuccEquiv_X_zero,finSuccEquiv_X_succ,Polynomial.coe_mapAlgHom,g,y]
  have root : Polynomial.aeval (x j) Q=0 := (DFunLike.congr_fun eq P).trans hP
  have alg : IsAlgebraic B (x j) := ⟨Q,qnz,root⟩
  exact ⟨alg.isIntegral,(Polynomial.natDegree_le_of_dvd (minpoly.dvd B (x j) root) qnz).trans
    ((Polynomial.natDegree_map_le ..).trans ((natDegree_finSuccEquiv P).le.trans ((degreeOf_le_totalDegree P _).trans deg)))⟩

end

/-- Combining n simple extensions of degree at most d gives a finite
extension of degree at most dⁿ; the generators may satisfy relations. -/
theorem fourierCoordinate_adjoin_bound {B F : Type} [Field B] [Field F] [Algebra B F]
    {n d : ℕ} (x : Fin n → F)
    (bound : ∀ j, IsIntegral B (x j) ∧ (minpoly B (x j)).natDegree ≤ d) :
    FiniteDimensional B (IntermediateField.adjoin B (Set.range x)) ∧
    finrank B (IntermediateField.adjoin B (Set.range x)) ≤ d^n := by
  induction n with
  | zero =>
    rw [Set.range_eq_empty,IntermediateField.adjoin_empty]
    exact ⟨inferInstance,by simp⟩
  | succ n ih =>
    let y (i : Fin n) := x i.succ
    obtain ⟨fd,rest⟩ := ih y (fun i ↦ bound i.succ)
    let : FiniteDimensional B (IntermediateField.adjoin B (Set.range y)) := fd
    let : FiniteDimensional B B⟮x 0⟯ := IntermediateField.adjoin.finiteDimensional (bound 0).1
    have range : Set.range x = {x 0} ∪ Set.range y := by
      ext u
      simp [Set.mem_range,Fin.exists_fin_succ,y,eq_comm]
    rw [range,IntermediateField.adjoin_union]
    refine ⟨inferInstance,(IntermediateField.finrank_sup_le _ _).trans ?_⟩
    rw [IntermediateField.adjoin.finrank (bound 0).1,pow_succ']
    exact Nat.mul_le_mul (bound 0).2 rest

/-- A single degree bound, independent of the field, variety or selected
coordinate basis. Taking the generic point of any top component for x
gives the degree of its component field over this coordinate projection. -/
theorem fourierCoordinate_uniformProjection (n r b : ℕ) :
    ∃ d, ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (S : Set (Vec k n)),
      complexity S b → dimAtMost S r → ∀ (x : Fin n → F),
      (∀ g ∈ vanishingIdeal k S, aeval x g=0) → ∀ a : Fin r → Fin n, AlgebraicIndependent k (x ∘ a) →
      let B := IntermediateField.adjoin k (Set.range (x ∘ a))
      FiniteDimensional B (IntermediateField.adjoin B (Set.range x)) ∧
      finrank B (IntermediateField.adjoin B (Set.range x)) ≤ d := by
  obtain ⟨d,rel⟩ := uniform_coordinate_relations b n (r+1)
  refine ⟨d^n,?_⟩
  intro k F _ _ _ _ S size dim x vanish a ind
  exact fourierCoordinate_adjoin_bound x (fourierCoordinate_minpoly_bound S
    (rel k S r size dim (by omega)) x vanish a ind)

end DimensionGrowth
