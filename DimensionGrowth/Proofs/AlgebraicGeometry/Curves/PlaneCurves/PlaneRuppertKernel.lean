/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneCurveTangentField
public import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic

/-! For an irreducible plane curve in characteristic zero, a closed form
with a single pole along the curve and numerator of degree below the curve
degree is a constant multiple of its logarithmic differential. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

private theorem ruppert_kernel_of_partial_ne {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (F P Q : Poly k 2) (irr : Irreducible F) (i j : Fin 2) (ne : i ≠ j)
    (regular : pderiv j F ≠ 0) (hp : P.totalDegree < F.totalDegree)
    (hq : Q.totalDegree < F.totalDegree)
    (closed : F * (pderiv j P - pderiv i Q) = P * pderiv j F - Q * pderiv i F) :
    ∃ c : k, P = c • pderiv i F ∧ Q = c • pderiv j F := by
  obtain ⟨L, _, _, φ, D, trdeg, kernel, tangent⟩ := planeCurve_tangentField F irr i j
  let A := pderiv i F
  let B := pderiv j F
  have small {T : Poly k 2} (ht : T.totalDegree < F.totalDegree) (vanish : φ T = 0) : T = 0 := by
    by_contra hn
    exact ht.not_ge (totalDegree_le_of_dvd_of_isDomain ((kernel _).mp vanish) hn)
  have hd : 0 < F.totalDegree := Nat.zero_lt_of_lt hp
  have partialDegree (a : Fin 2) : (pderiv a F).totalDegree < F.totalDegree :=
    (totalDegree_pderiv_le a F).trans_lt (by omega)
  have nzB : φ B ≠ 0 := fun vanish ↦ regular (small (partialDegree j) vanish)
  have nzD : D ≠ 0 := by
    intro h
    have dx := tangent (X i)
    rw [h] at dx
    simp only [zero_apply, pderiv_X_self, pderiv_X_of_ne ne, mul_one, mul_zero,
      sub_zero] at dx
    exact nzB dx.symm
  have zeroF : φ F = 0 := (kernel _).mpr dvd_rfl
  have along := congrArg φ closed
  simp only [map_sub, map_mul, zeroF, zero_mul] at along
  have rel : φ P * φ B = φ Q * φ A := sub_eq_zero.mp along.symm
  have diff := congrArg (fun T : Poly k 2 ↦ φ (pderiv j T)) closed
  simp only [pderiv_mul, map_sub, map_add, map_mul, zeroF, zero_mul, add_zero,
    pderiv_comm j i F] at diff
  have wronskian : φ B * D (φ Q) - φ Q * D (φ B) = 0 := by
    rw [tangent, tangent]
    dsimp [A, B] at rel ⊢
    simp only [map_mul, map_sub]
    linear_combination -(φ (pderiv j F)) * diff - φ (pderiv j (pderiv j F)) * rel
  have constant : D (φ Q / φ B) = 0 := by
    simp only [D.leibniz_div, smul_eq_mul, wronskian, mul_zero]
  obtain ⟨c, hc⟩ := curveField_derivation_constants trdeg D nzD _ constant
  have qval : φ Q = algebraMap k L c * φ B := ((eq_div_iff nzB).mp hc).symm
  have pval : φ P = algebraMap k L c * φ A := by
    apply mul_right_cancel₀ nzB
    rw [rel, qval]
    ring
  have lift {T U : Poly k 2} (ht : T.totalDegree < F.totalDegree)
      (hu : U.totalDegree < F.totalDegree) (eq : φ T = algebraMap k L c * φ U) :
      T = c • U := by
    apply sub_eq_zero.mp
    apply small ((totalDegree_sub _ _).trans_lt (max_lt ht ((totalDegree_smul_le c U).trans_lt hu)))
    rw [map_sub, map_smul, eq, Algebra.smul_def, sub_self]
  exact ⟨c, lift hp (partialDegree i) pval, lift hq (partialDegree j) qval⟩

/-- The bounded-degree kernel of Ruppert's closedness equation for an
irreducible plane polynomial consists of the scalar multiples of its gradient.
No smoothness hypothesis is required. -/
theorem planeRuppert_irreducible_kernel {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (F P Q : Poly k 2) (irr : Irreducible F) (hp : P.totalDegree < F.totalDegree)
    (hq : Q.totalDegree < F.totalDegree)
    (closed : F * (pderiv 1 P - pderiv 0 Q) = P * pderiv 1 F - Q * pderiv 0 F) :
    ∃ c : k, P = c • pderiv 0 F ∧ Q = c • pderiv 1 F := by
  by_cases hy : pderiv 1 F = 0
  · have hx : pderiv 0 F ≠ 0 := by
      intro hx
      have grad (t : Fin 2) : pderiv t F = 0 := by fin_cases t <;> assumption
      have deg := congrArg totalDegree (eq_C_constantCoeff_of_forall_pderiv_eq_zero grad)
      simp only [totalDegree_C] at deg
      omega
    have swapped : F * (pderiv 0 Q - pderiv 1 P) = Q * pderiv 0 F - P * pderiv 1 F := by
      linear_combination -closed
    obtain ⟨c, hQ, hP⟩ := ruppert_kernel_of_partial_ne F Q P irr 1 0 (by decide) hx hq hp swapped
    exact ⟨c, hP, hQ⟩
  · exact ruppert_kernel_of_partial_ne F P Q irr 0 1 (by decide) hy hp hq closed

end DimensionGrowth
