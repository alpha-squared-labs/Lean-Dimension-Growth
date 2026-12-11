/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveDoubleContactInterpolation
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Bounded interpolation supplies all the independent directions needed
in a contact chart, while allowing fixed vanishing at additional points.
The same bound at infinity persists in every specialized section. -/

@[expose] public noncomputable section
open Polynomial
namespace DimensionGrowth.CurveInterpolation

variable {k R F Γ ν : Type*} [Field k] [CommRing R] [Algebra k R] [Field F] [Algebra k F]
  [LinearOrderedCommGroupWithZero Γ]

/-- Simultaneous interpolation gives an identity evaluation matrix at
the moving marks and zero values at every auxiliary mark. -/
theorem exists_bounded_contactDirections {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (z : Option ι ⊕ κ → R →ₐ[k] k) (e : R →ₐ[k] F) (den : F) (v : ν → Valuation F Γ)
    (interpolate : ∀ values : Option ι ⊕ κ → k, ∃ r : R, (∀ i, z i r = values i) ∧
      ∀ j, v j (e r / den) ≤ 1) :
    ∃ w : Option ι → R,
      (Matrix.of (fun l i : Option ι ↦ z (Sum.inl i) (w l))).det = 1 ∧
      (∀ l i, z (Sum.inr i) (w l) = 0) ∧ ∀ l j, v j (e (w l) / den) ≤ 1 := by
  classical
  let η (l : Option ι) : Option ι ⊕ κ → k := Sum.elim (fun i ↦ if l = i then 1 else 0) (fun _ ↦ 0)
  choose w hw bounded using fun l ↦ interpolate (η l)
  refine ⟨w,?_,fun l i ↦ hw l (Sum.inr i),bounded⟩
  rw [show Matrix.of (fun l i : Option ι ↦ z (Sum.inl i) (w l)) = 1 from ?_,Matrix.det_one]
  ext l i
  simpa [η,Matrix.one_apply] using hw l (Sum.inl i)

/-- Every specialized numerator divided by its distinguished denominator
is regular at the designated places above infinity. The coefficients may
vary freely in the constant field. -/
theorem contactSection_bounded {ι : Type*} [Fintype ι]
    (e : R →ₐ[k] F) (v : ν → Valuation F Γ) [∀ j, (v j).IsTrivialOn k] (d : R)
    (w : ι → R) (den : F) (base : ∀ j, v j (e d / den) ≤ 1)
    (bounded : ∀ l j, v j (e (w l) / den) ≤ 1) (c : ι → k) (j : ν) :
    v j (e (d + ∑ l, c l • w l) / den) ≤ 1 := by
  rw [map_add,map_sum,add_div,show (∑ l, e (c l • w l)) / den = ∑ l, e (c l • w l) / den from
    by simp only [div_eq_mul_inv,Finset.sum_mul]]
  apply ((v j).map_add _ _).trans
  apply max_le (base j)
  apply (v j).map_sum_le
  intro l _
  rw [map_smul,Algebra.smul_def,mul_div_assoc,map_mul]
  exact (mul_le_mul' (Valuation.IsTrivialOn.valuation_algebraMap_le_one (v j) _) (bounded l j)).trans_eq (one_mul _)

/-- The polynomial whose roots are a finite set of distinct parameters
has a nonzero derivative at each of those parameters, also in positive
characteristic. -/
theorem finiteParameterProduct_simple (s : Finset k) {u : k} (hu : u ∈ s) :
    let h := s.prod fun c ↦ X - C c
    Polynomial.eval u h = 0 ∧ Polynomial.eval u h.derivative ≠ 0 := by
  classical
  let f (c : k) : k[X] := X - C c
  have eq := Finset.prod_erase_mul (s := s) f hu
  change eval u (s.prod f) = 0 ∧ eval u (s.prod f).derivative ≠ 0
  rw [← eq,derivative_mul]
  simp [f,eval_prod]
  exact Finset.prod_ne_zero_iff.mpr fun r hr ↦ sub_ne_zero.mpr (Finset.mem_erase.mp hr).1.symm

end DimensionGrowth.CurveInterpolation
