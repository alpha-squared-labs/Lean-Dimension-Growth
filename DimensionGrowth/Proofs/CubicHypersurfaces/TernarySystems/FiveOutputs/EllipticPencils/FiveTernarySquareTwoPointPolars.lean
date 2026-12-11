/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Singular ternary quadrics through two distinct rational points.
In coordinates where the two points are the first and last basis lines,
the determinant factors into one linear and one nonsingular quadratic
factor on the four-dimensional coefficient space. -/
public noncomputable section
open Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]

private theorem twoPointCoefficients (V : Submodule k (Vec k 4))
    (sing : ∀ x ∈ V, x 0 * (2*x 1*x 2-x 0*x 3) = 0) :
    (∀ x ∈ V, x 0 = 0) ∨ finrank k V ≤ 2 := by
  classical
  by_cases all : ∀ x ∈ V, x 0 = 0
  · exact Or.inl all
  right
  push Not at all
  obtain ⟨u,hu,nu⟩ := all
  let q (x : Vec k 4) := 2*x 1*x 2-x 0*x 3
  have vanish (x : Vec k 4) (hx : x ∈ V) : q x = 0 := by
    by_cases nz : x 0 ≠ 0
    · exact (mul_eq_zero.mp (sing x hx)).resolve_left nz
    have zero := not_ne_iff.mp nz
    have a := (mul_eq_zero.mp (sing (u+x) (V.add_mem hu hx))).resolve_left
      (by simpa [zero] using nu)
    have b := (mul_eq_zero.mp (sing (u-x) (V.sub_mem hu hx))).resolve_left
      (by simpa [zero] using nu)
    have c := (mul_eq_zero.mp (sing u hu)).resolve_left nu
    simp only [Pi.add_apply,Pi.sub_apply] at a b
    dsimp [q]
    linear_combination (a+b)/2-c
  let p (i : Fin 4) := LinearMap.proj (R:=k) (φ:=fun _ : Fin 4 ↦ k) i
  let D : Vec k 4 →ₗ[k] Vec k 4 := LinearMap.pi ![-p 3, (2:k) • p 2, (2:k) • p 1, -p 0]
  have val (x : Vec k 4) : D x = ![-x 3, 2*x 2, 2*x 1, -x 0] := by
    funext i
    fin_cases i <;> rfl
  have inject : Function.Injective D := by
    intro x y eq
    rw [val,val] at eq
    funext i
    fin_cases i
    · simpa using congrFun eq 3
    · simpa using congrFun eq 2
    · simpa using congrFun eq 1
    · simpa using congrFun eq 0
  have orth : V.map D ≤ coordinateAnnihilator V := by
    rintro _ ⟨x,hx,rfl⟩
    apply (mem_coordinateAnnihilator _ _).mpr
    intro y hy
    rw [val,dotProduct,Fin.sum_univ_four]
    change -x 3*y 0 + 2*x 2*y 1 + 2*x 1*y 2 + -x 0*y 3 = 0
    have h := vanish (x+y) (V.add_mem hx hy)
    dsimp [q] at h
    linear_combination h - vanish x hx - vanish y hy
  have dim := (V.equivMapOfInjective D inject).finrank_eq
  have low := Submodule.finrank_mono orth
  have total := coordinateAnnihilator_rank V
  omega

/-- If a space of at least three independent singular ternary forms
vanishes at the first and third basis points, every form vanishes on
their common projective line. -/
theorem twoPoint_singularTernary_commonLine (W : Submodule k (Mat k 3))
    (symmetric : ∀ M ∈ W, M.IsSymm)
    (ends : ∀ M ∈ W, M 0 0 = 0 ∧ M 2 2 = 0)
    (sing : ∀ M ∈ W, M.det = 0) (large : 3 ≤ finrank k W) :
    ∀ M ∈ W, ∀ x : Vec k 3, x 1 = 0 → x ⬝ᵥ (M *ᵥ x) = 0 := by
  let e (i j : Fin 3) := Matrix.entryLinearMap k k i j
  let L : Mat k 3 →ₗ[k] Vec k 4 := LinearMap.pi ![e 0 2,e 0 1,e 1 2,e 1 1]
  let f := L.comp W.subtype
  have coords (M : Mat k 3) : L M = ![M 0 2,M 0 1,M 1 2,M 1 1] := by
    funext i
    fin_cases i <;> rfl
  have inj : Function.Injective f := by
    intro M N eq
    change L M.val = L N.val at eq
    rw [coords,coords] at eq
    have a := congrFun eq 0
    have b := congrFun eq 1
    have c := congrFun eq 2
    have d := congrFun eq 3
    dsimp at a b c d
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> first
      | assumption
      | exact ((ends _ M.property).1.trans (ends _ N.property).1.symm)
      | exact ((ends _ M.property).2.trans (ends _ N.property).2.symm)
      | rw [(symmetric _ M.property).apply,(symmetric _ N.property).apply]; assumption
  have det (v : Vec k 4) (hv : v ∈ f.range) : v 0 * (2*v 1*v 2-v 0*v 3)=0 := by
    obtain ⟨M,rfl⟩ := hv
    change (L M.val) 0 * (2*(L M.val) 1*(L M.val) 2-(L M.val) 0*(L M.val) 3) = 0
    rw [coords]
    have h := sing _ M.property
    rw [Matrix.det_fin_three,(ends _ M.property).1,(ends _ M.property).2,
      (symmetric _ M.property).apply 0 1,(symmetric _ M.property).apply 0 2,
      (symmetric _ M.property).apply 1 2] at h
    dsimp
    linear_combination h
  rcases twoPointCoefficients f.range det with zero | small
  · intro M hM x hx
    have edge := zero _ (f.mem_range_self ⟨M,hM⟩)
    change M 0 2 = 0 at edge
    simp [dotProduct,mulVec,Fin.sum_univ_three,hx,(ends M hM).1,(ends M hM).2,
      edge,(symmetric M hM).apply 0 2]
  · rw [LinearMap.finrank_range_of_inj inj] at small
    omega

end DimensionGrowth
