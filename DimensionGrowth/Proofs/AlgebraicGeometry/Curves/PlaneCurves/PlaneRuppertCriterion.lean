/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneRuppertKernel
import TauCeti.Algebra.MvPolynomial.Units
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic

/-! A proper factor produces additional closed differentials. For a repeated
factor g, the numerators of dg/g and dg/g² differ by the nonconstant factor g.
For a simple factor the residue along g forces a putative scalar to equal one. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- The polynomial equation expressing closedness of (P dx + Q dy)/F. -/
@[expose] def planeRuppertClosed {k : Type} [CommRing k] (F P Q : Poly k 2) : Prop :=
  F * (pderiv 1 P - pderiv 0 Q) = P * pderiv 1 F - Q * pderiv 0 F

private theorem some_partial_ne {k : Type} [Field k] [CharZero k] {g : Poly k 2}
    (pos : 0 < g.totalDegree) : ∃ i, pderiv i g ≠ 0 := by
  by_contra! h
  have eq := congrArg totalDegree (eq_C_constantCoeff_of_forall_pderiv_eq_zero h)
  simp only [totalDegree_C] at eq
  omega

private theorem logarithmic_closed {k : Type} [Field k] (g h : Poly k 2) :
    planeRuppertClosed (g*h) (h*pderiv 0 g) (h*pderiv 1 g) := by
  simp only [planeRuppertClosed, pderiv_mul, pderiv_comm 1 0 g]
  ring

private theorem pole_two_closed {k : Type} [Field k] (g u : Poly k 2) :
    planeRuppertClosed (g*(g*u)) (u*pderiv 0 g) (u*pderiv 1 g) := by
  simp only [planeRuppertClosed, pderiv_mul, pderiv_comm 1 0 g]
  ring

/-- Over an algebraically closed field of characteristic zero, the bounded
closedness equation characterizes irreducibility, including for nonsquarefree F. -/
theorem planeRuppert_irreducible_iff {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (F : Poly k 2) (pos : 0 < F.totalDegree) :
    Irreducible F ↔ ∀ P Q : Poly k 2, P.totalDegree < F.totalDegree →
      Q.totalDegree < F.totalDegree → planeRuppertClosed F P Q →
      ∃ c : k, P = c • pderiv 0 F ∧ Q = c • pderiv 1 F := by
  refine ⟨fun irr P Q ↦ planeRuppert_irreducible_kernel F P Q irr, ?_⟩
  intro one
  have nF : F ≠ 0 := fun h ↦ by simp only [h, totalDegree_zero, lt_self_iff_false] at pos
  have nuF : ¬ IsUnit F := fun u ↦ pos.ne' ((isUnit_iff_totalDegree_eq_zero nF).mp u)
  obtain ⟨g, irrg, h, fac⟩ := WfDvdMonoid.exists_irreducible_factor nuF nF
  have ng := irrg.ne_zero
  have nh := right_ne_zero_of_mul (fac ▸ nF)
  have dg : 0 < g.totalDegree := Nat.pos_of_ne_zero fun eq ↦
    irrg.not_isUnit ((isUnit_iff_totalDegree_eq_zero ng).mpr eq)
  have deg : F.totalDegree = g.totalDegree + h.totalDegree := by
    rw [fac, totalDegree_mul_of_isDomain ng nh]
  have logDegree (i : Fin 2) : (h * pderiv i g).totalDegree < F.totalDegree := by
    have d := totalDegree_pderiv_le i g
    exact (totalDegree_mul ..).trans_lt (by omega)
  obtain ⟨c, h0, h1⟩ := one _ _ (logDegree 0) (logDegree 1) (fac ▸ logarithmic_closed g h)
  have logEq (i : Fin 2) : h * pderiv i g = C c * pderiv i F := by
    rw [C_mul']
    fin_cases i <;> assumption
  obtain ⟨i, di⟩ := some_partial_ne dg
  by_cases repeated : g ∣ h
  · obtain ⟨u, hu⟩ := repeated
    have nu := right_ne_zero_of_mul (hu ▸ nh)
    have du := totalDegree_mul_of_isDomain ng nu
    rw [← hu] at du
    have d2 (j : Fin 2) : (u * pderiv j g).totalDegree < F.totalDegree := by
      have b := totalDegree_pderiv_le j g
      exact (totalDegree_mul ..).trans_lt (by omega)
    have closed2 : planeRuppertClosed F (u * pderiv 0 g) (u * pderiv 1 g) := by
      rw [fac, hu]
      exact pole_two_closed g u
    obtain ⟨e, h0, h1⟩ := one _ _ (d2 0) (d2 1) closed2
    have second (j : Fin 2) : u * pderiv j g = C e * pderiv j F := by
      rw [C_mul']
      fin_cases j <;> assumption
    have nDF : pderiv i F ≠ 0 := right_ne_zero_of_mul ((second i) ▸ mul_ne_zero nu di)
    have nC : C c ≠ (0 : Poly k 2) := left_ne_zero_of_mul ((logEq i) ▸ mul_ne_zero nh di)
    have factor : g * C e = C c := by
      apply mul_right_cancel₀ nDF
      rw [mul_assoc, ← second i, ← mul_assoc, ← hu, logEq]
    have contradiction := totalDegree_le_of_dvd_of_isDomain (Dvd.intro (C e) factor) nC
    rw [totalDegree_C] at contradiction
    exact False.elim (dg.not_ge contradiction)
  · obtain ⟨L, _, _, φ, _, _, kernel, _⟩ := planeCurve_tangentField g irrg 0 1
    have zero : φ g = 0 := (kernel _).mpr dvd_rfl
    have nH : φ h ≠ 0 := fun z ↦ repeated ((kernel _).mp z)
    have part : φ (pderiv i g) ≠ 0 := by
      intro z
      have low := totalDegree_pderiv_le i g
      have high := totalDegree_le_of_dvd_of_isDomain ((kernel _).mp z) di
      omega
    have scalar : c = 1 := by
      have eq := congrArg φ (logEq i)
      rw [fac, pderiv_mul] at eq
      simp only [map_mul, map_add, zero, zero_mul, add_zero] at eq
      have hC : φ (C c) = 1 := by
        apply mul_right_cancel₀ (mul_ne_zero part nH)
        rw [← eq, one_mul, mul_comm]
      apply (algebraMap k L).injective
      simpa only [map_one] using (show algebraMap k L c = 1 from (φ.commutes c).symm.trans hC)
    have all (j : Fin 2) : pderiv j h = 0 := by
      have eq := logEq j
      rw [scalar, map_one, one_mul, fac, pderiv_mul] at eq
      exact (mul_eq_zero.mp (by linear_combination -eq : g * pderiv j h = 0)).resolve_left ng
    have constant := congrArg totalDegree (eq_C_constantCoeff_of_forall_pderiv_eq_zero all)
    rw [totalDegree_C] at constant
    rw [fac, irreducible_mul_isUnit ((isUnit_iff_totalDegree_eq_zero nh).mpr constant)]
    exact irrg

end DimensionGrowth
