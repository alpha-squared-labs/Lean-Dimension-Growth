/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryQuarticPencil
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.QuarticDoubleCoverWeierstrass

/-! The Weierstrass family for the square-centre sevenfold. Its Frobenius
traces use the original field of summation. The correction for a whole
affine line in the exceptional chart is retained, even at singular fibres. -/

@[expose] public noncomputable section
open Polynomial
open scoped Classical
namespace DimensionGrowth

/-- An integral model for the fixed monic quartic, with parameters
`m,d,e` and pencil coordinate `t`. -/
def fixedSquareDoubleCover {R : Type} [CommRing R] (m d e t : R) : QuarticDoubleCover R :=
  let A := 2*(m+t) - e
  let B := 2*(m+t)*(e-m-t) - d - 5*m - 3*t
  ⟨A, B, 2*A*B - (4*m + 2*e*(d+m+t)), B^2 - (d+m+t)^2⟩

theorem fixedSquareDoubleCover_value {R : Type} [CommRing R] (m d e t x : R) :
    (fixedSquareDoubleCover m d e t).value x = fixedSquareQuarticValue m d e t x := by
  unfold fixedSquareDoubleCover QuarticDoubleCover.value QuarticDoubleCover.quadratic fixedSquareQuarticValue
  dsimp
  ring

variable {k : Type} [Field k]

theorem fixedSquareDoubleCover_slope (m d e t x : k) :
    (fixedSquareDoubleCover m d e t).slope x = (fixedSquareQuartic m d e t).derivative.eval x := by
  simp only [fixedSquareDoubleCover, QuarticDoubleCover.slope, QuarticDoubleCover.quadratic,
    fixedSquareQuartic, derivative_add, derivative_X_pow, derivative_C_mul_X_pow, derivative_C_mul_X,
    derivative_C, eval_zero, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    Nat.reduceSub, Nat.cast_ofNat]
  ring

theorem fixedSquareCurve_map {R E : Type} [CommRing R] [CommRing E] (φ : R →+* E) (m d e t : R) :
    (fixedSquareDoubleCover m d e t).curve.map φ =
      (fixedSquareDoubleCover (φ m) (φ d) (φ e) (φ t)).curve := by
  ext <;> simp [QuarticDoubleCover.curve, fixedSquareDoubleCover, WeierstrassCurve.map, map_ofNat]

/-- Geometric squarefreeness in the original pencil is precisely
ellipticity of this Weierstrass curve over the base field. -/
theorem fiveTernary_fixedSquareCurve_elliptic_iff [NeZero (2:k)] (m d e t : k) :
    (fixedSquareDoubleCover m d e t).curve.IsElliptic ↔ fixedSquareQuarticSmooth m d e t := by
  let φ := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨fun h ↦ NeZero.ne (2:k) (φ.injective (by simpa only [map_ofNat, map_zero] using h))⟩
  let D := fixedSquareDoubleCover m d e t
  let D' := fixedSquareDoubleCover (φ m) (φ d) (φ e) (φ t)
  have disc : D.curve.Δ = 0 ↔ D'.curve.Δ = 0 := by
    rw [← fixedSquareCurve_map φ, WeierstrassCurve.map_Δ, map_eq_zero]
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  change (¬ D.curve.Δ = 0) ↔ _
  rw [disc, D'.discriminant_eq_zero_iff]
  simp only [D', fixedSquareDoubleCover_value, fixedSquareDoubleCover_slope,
    fixedSquareQuarticSmooth, fixedSquareQuartic_eval, not_exists, not_and]
  rfl

private theorem fixedSquareDoubleCover_nontrivial [NeZero (2:k)] (m d e t : k)
    (smooth : fixedSquareQuarticSmooth m d e t) :
    ¬ ((fixedSquareDoubleCover m d e t).L = 0 ∧ (fixedSquareDoubleCover m d e t).M = 0) := by
  let D := fixedSquareDoubleCover m d e t
  have good := (fiveTernary_fixedSquareCurve_elliptic_iff m d e t).mpr smooth
  have disc : D.curve.Δ ≠ 0 := good.isUnit.ne_zero
  rintro ⟨l,m₀⟩
  apply disc
  change D.L = 0 at l
  change D.M = 0 at m₀
  simp [QuarticDoubleCover.curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, l, m₀]

variable [Fintype k] [NeZero (2:k)]

/-- Exact pointwise comparison in all fibres: the two rational points at
infinity contribute the constant minus one, and a square fibre contributes
the displayed additional copy of the base field. -/
theorem fiveTernary_fixedSquareCurve_trace (m d e t : k) :
    let D := fixedSquareDoubleCover m d e t
    (fixedSquareQuarticPoints m d e t : ℂ) - Fintype.card k =
      -(D.curve.frobeniusTrace : ℂ) - 1 + (if D.L = 0 ∧ D.M = 0 then (Fintype.card k : ℂ) else 0) := by
  intro D
  have count := D.pointCount
  simp only [D, fixedSquareDoubleCover_value] at count
  change fixedSquareQuarticPoints m d e t + 2 = D.curve.pointCount +
    (if D.L = 0 ∧ D.M = 0 then Fintype.card k else 0) at count
  rw [WeierstrassCurve.frobeniusTrace_def, Nat.card_eq_fintype_card, Int.cast_sub, Int.cast_add,
    Int.cast_one, Int.cast_natCast, Int.cast_natCast]
  split_ifs at count ⊢ with h
  · have eq : (fixedSquareQuarticPoints m d e t:ℂ) + 2 = D.curve.pointCount + (Fintype.card k:ℂ) := by
      exact_mod_cast count
    linear_combination eq
  · have eq : (fixedSquareQuarticPoints m d e t:ℂ) + 2 = D.curve.pointCount := by
      exact_mod_cast (count.trans (Nat.add_zero _))
    linear_combination eq

/-- Only the trace on the genuine elliptic fibres enters the remaining
Fourier estimate. The family and the character are both over `k`. -/
def FixedSquareEllipticTraceBound : Prop :=
  ∃ (p : ℕ) (A : ℝ), ∀ (k : Type) [Field k] [Fintype k], max 3 p < ringChar k →
    ∀ (m d e : k) (ψ : AddChar k ℂ), ψ ≠ 1 →
      ‖∑ t : k with (fixedSquareDoubleCover m d e t).curve.IsElliptic,
        ψ t * ((fixedSquareDoubleCover m d e t).curve.frobeniusTrace : ℂ)‖ ≤ A * residueSize k

/-- On the elliptic open the two Fourier sums add up to a sum of the
character over at most sixteen omitted fibres. This error is independent of q. -/
theorem fiveTernary_fixedSquareCurve_fourierError [NeZero (3:k)] (m d e : k)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    ‖(∑ t : k with fixedSquareQuarticSmooth m d e t, ψ t*((fixedSquareQuarticPoints m d e t:ℂ)-Fintype.card k)) +
      (∑ t : k with (fixedSquareDoubleCover m d e t).curve.IsElliptic,
        ψ t*((fixedSquareDoubleCover m d e t).curve.frobeniusTrace:ℂ))‖ ≤ 16 := by
  simp_rw [fiveTernary_fixedSquareCurve_elliptic_iff]
  rw [← Finset.sum_add_distrib]
  let good := Finset.univ.filter (fixedSquareQuarticSmooth m d e)
  let bad := Finset.univ.filter (fun t ↦ ¬ fixedSquareQuarticSmooth m d e t)
  have fibre (t : k) (ht : t ∈ good) :
      ψ t*((fixedSquareQuarticPoints m d e t:ℂ)-Fintype.card k) +
        ψ t*((fixedSquareDoubleCover m d e t).curve.frobeniusTrace:ℂ) = -ψ t := by
    rw [fiveTernary_fixedSquareCurve_trace, ite_eq_right (fixedSquareDoubleCover_nontrivial m d e t (Finset.mem_filter.mp ht).2)]
    ring
  rw [Finset.sum_congr rfl fibre, Finset.sum_neg_distrib]
  have total : (∑ t ∈ good, ψ t) + (∑ t ∈ bad, ψ t) = 0 :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).trans (AddChar.sum_eq_zero_of_ne_one nt)
  rw [show -(∑ t ∈ good, ψ t) = ∑ t ∈ bad, ψ t by linear_combination -total]
  calc
    _ ≤ ∑ t ∈ bad, ‖ψ t‖ := norm_sum_le ..
    _ = (bad.card:ℝ) := by simp
    _ ≤ 16 := by exact_mod_cast fiveTernary_fixedSquareQuartic_singularCount m d e

private theorem transferFourierEstimate (z w : ℂ) (A q : ℝ) (qpos : 1 ≤ q)
    (err : ‖z+w‖ ≤ 16) (small : ‖w‖ ≤ A*q) : ‖z‖ ≤ (A+16)*q := by
  have h := norm_sub_le (z+w) w
  rw [add_sub_cancel_right] at h
  linarith

/-- The remaining elliptic trace estimate is equivalent, with absolute
constants, to the Fourier estimate on the smooth quartic pencil. -/
theorem fiveTernary_fixedSquareElliptic_iff_quartic :
    FixedSquareEllipticTraceBound ↔ SmoothSquareQuarticPencilBound := by
  constructor <;> rintro ⟨p,A,est⟩ <;> refine ⟨p,A+16,?_⟩ <;> intro k _ _ large m d e ψ nt
  all_goals
    have char : 3 < ringChar k := (le_max_left ..).trans_lt large
    let : NeZero (2:k) := ⟨Ring.two_ne_zero (by omega)⟩
    let : NeZero (3:k) := ⟨fun h ↦ char.not_ge (Nat.le_of_dvd (by decide) ((ringChar.spec k 3).mp (by simpa using h)))⟩
    have err := fiveTernary_fixedSquareCurve_fourierError m d e ψ nt
    have qpos : 1 ≤ residueSize k := by unfold residueSize; exact_mod_cast Fintype.card_pos (α:=k)
  · exact transferFourierEstimate _ _ _ _ qpos err (est k large m d e ψ nt)
  · rw [add_comm] at err
    exact transferFourierEstimate _ _ _ _ qpos err (est k large m d e ψ nt)

end DimensionGrowth
