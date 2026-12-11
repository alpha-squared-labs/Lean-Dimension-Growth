/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneCubicWeierstrassCount
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Singular
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! The singular part of the Weierstrass trace bound over a finite field.
A slope through the rational singularity determines exactly one other
affine point unless it is a root of the tangent quadratic. -/

public noncomputable section
open Polynomial WeierstrassCurve
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

/-- At discriminant zero the trace is the number of rational tangent
directions minus one, counting distinct directions even in characteristic two. -/
theorem singularWeierstrass_trace (W : WeierstrassCurve k) (disc : W.Δ = 0) :
    ∃ r : ℕ, r ≤ 2 ∧ W.frobeniusTrace = (r : ℤ) - 1 := by
  classical
  obtain ⟨x₀, y₀, sing⟩ := WeierstrassCurve.Affine.exists_isSingular_of_Δ_eq_zero W.toAffine disc
  let T : k[X] := C 1 * X ^ 2 + C W.a₁ * X + C (-(3*x₀ + W.a₂))
  have degree : T.natDegree = 2 := natDegree_quadratic one_ne_zero
  have nz : T ≠ 0 := fun h ↦ by simp [h] at degree
  have ev (t : k) : T.eval t = t^2 + W.a₁*t - (3*x₀ + W.a₂) := by simp [T, sub_eq_add_neg]
  let S := {p : k × k // W.toAffine.Equation p.1 p.2}
  have slope {x y : k} (eq : W.toAffine.Equation x y) (hx : x ≠ x₀) :
      T.eval ((y-y₀)/(x-x₀)) = x-x₀ := by
    rw [ev]
    have poly := (WeierstrassCurve.Affine.equation_iff_of_isSingular sing x y).mp eq
    have nd := sub_ne_zero.mpr hx
    field_simp
    linear_combination poly
  let e : {t : k // T.eval t ≠ 0} ≃ {p : S // p.val.1 ≠ x₀} :=
    { toFun := fun t ↦
        ⟨⟨(x₀ + T.eval t.val, y₀ + t.val * T.eval t.val),
          (WeierstrassCurve.Affine.equation_iff_of_isSingular sing _ _).mpr (by
            simp only [add_sub_cancel_left]
            rw [ev]
            ring)⟩, by simpa using t.property⟩
      invFun := fun p ↦ ⟨(p.val.val.2-y₀)/(p.val.val.1-x₀), by
        rw [slope p.val.property p.property]
        exact sub_ne_zero.mpr p.property⟩
      left_inv := fun t ↦ Subtype.ext (by
        dsimp
        simp only [add_sub_cancel_left, mul_div_cancel_right₀ _ t.property])
      right_inv := fun p ↦ Subtype.ext (Subtype.ext (Prod.ext (by
        dsimp
        rw [slope p.val.property p.property]
        abel) (by
        dsimp
        rw [slope p.val.property p.property, div_mul_cancel₀ _ (sub_ne_zero.mpr p.property)]
        abel))) }
  have vertical : Nat.card {p : S // p.val.1 = x₀} = 1 := by
    have on := (WeierstrassCurve.Affine.isSingular_iff_equation_and_not_nonsingular.mp sing).1
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨⟨(x₀,y₀),on⟩,rfl⟩, ?_⟩
    rintro ⟨⟨⟨x,y⟩,eq⟩,hx⟩
    change x = x₀ at hx
    subst x
    have hy := (WeierstrassCurve.Affine.equation_iff_of_isSingular sing x₀ y).mp eq
    have zero : (y-y₀)^2 = 0 := by simpa using hy
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp zero))))
  have roots : Nat.card {t : k // T.eval t = 0} = (T.rootSet k).ncard := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun t ↦ by
      simp [Polynomial.mem_rootSet, nz])
  have points := Nat.card_congr (Equiv.sumCompl (fun p : S ↦ p.val.1 = x₀))
  have params := Nat.card_congr (Equiv.sumCompl (fun t : k ↦ T.eval t = 0))
  rw [Nat.card_sum, vertical, ← Nat.card_congr e] at points
  rw [Nat.card_sum, roots] at params
  refine ⟨(T.rootSet k).ncard, (T.ncard_rootSet_le k).trans degree.le, ?_⟩
  rw [W.frobeniusTrace_def, W.pointCount_def, Nat.cast_add, Nat.cast_one]
  change (Nat.card k : ℤ) + 1 - ((Nat.card S : ℤ) + 1) = _
  have countPoints : 1 + (Nat.card {t : k // T.eval t ≠ 0} : ℤ) = Nat.card S := by
    exact_mod_cast points
  have countSlopes : ((T.rootSet k).ncard : ℤ) + Nat.card {t : k // T.eval t ≠ 0} = Nat.card k := by
    exact_mod_cast params
  linarith only [countPoints, countSlopes]

/-- The Hasse input restricted to nonsingular elliptic curves, expressed
with the point type including the point at infinity. -/
def ellipticWeierstrassTraceBound : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (W : WeierstrassCurve k) [W.IsElliptic],
    ((Nat.card k : ℤ) + 1 - Nat.card W.toAffine.Point)^2 ≤ 4 * (Nat.card k : ℤ)

/-- In a given field, the trace inequality for an arbitrary model follows
from its elliptic case and the explicit singular count. -/
theorem weierstrass_trace_of_ellipticModel (W : WeierstrassCurve k)
    (elliptic : ∀ [W.IsElliptic], ((Nat.card k : ℤ) + 1 - Nat.card W.toAffine.Point)^2 ≤ 4*(Nat.card k : ℤ)) :
    ((Nat.card k : ℤ) - Nat.card {p : k × k // W.toAffine.Equation p.1 p.2})^2 ≤ 4*(Nat.card k : ℤ) := by
  have eq : (Nat.card k : ℤ) - Nat.card {p : k × k // W.toAffine.Equation p.1 p.2} = W.frobeniusTrace := by
    rw [W.frobeniusTrace_def, W.pointCount_def, Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]
  rw [eq]
  by_cases disc : W.Δ = 0
  · obtain ⟨r, small, form⟩ := singularWeierstrass_trace W disc
    have pos : (1 : ℤ) ≤ Nat.card k := by exact_mod_cast (Nat.card_pos (α := k))
    have unit : ((r : ℤ) - 1)^2 ≤ 1 := by interval_cases r <;> norm_num
    rw [form]
    exact unit.trans (by linarith only [pos])
  · let : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr disc⟩
    rw [W.frobeniusTrace_eq_card_point]
    exact elliptic

/-- The remaining Frobenius bound need only be proved on elliptic curves. -/
theorem weierstrassTraceBound_iff_elliptic : weierstrassTraceBound ↔ ellipticWeierstrassTraceBound := by
  constructor
  · intro trace k _ _ W _
    rw [← W.frobeniusTrace_eq_card_point, W.frobeniusTrace_def, W.pointCount_def, Nat.cast_add, Nat.cast_one,
      add_sub_add_right_eq_sub]
    exact trace k W
  · intro elliptic k _ _ W
    exact weierstrass_trace_of_ellipticModel W (fun [_] ↦ elliptic k W)

end DimensionGrowth
