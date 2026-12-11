/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Coprime.Lemmas

/-! The two normal binary quadrics along a line missing the singularities
of a cubic surface have no nonzero linear syzygy. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k]

/-- A common factor of two binary forms with no common projective zero
divides powers of both distinct coordinate variables. -/
theorem binaryForms_relPrime (F G : Poly k 2)
    (noZero : ∀ x : Vec k 2, eval x F = 0 → eval x G = 0 → x = 0) : IsRelPrime F G := by
  let I := Ideal.span ({F,G} : Set (Poly k 2))
  have powers (i : Fin 2) : ∃ t : ℕ, X i ^ t ∈ I := by
    change X i ∈ I.radical
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    intro x hx
    have hF : eval x F = 0 := hx F (Ideal.subset_span (by simp))
    have hG : eval x G = 0 := hx G (Ideal.subset_span (by simp))
    change eval x (X i) = 0
    rw [eval_X,noZero x hF hG]; rfl
  obtain ⟨a,ha⟩ := powers 0
  obtain ⟨b,hb⟩ := powers 1
  have coords : IsRelPrime (X 0 : Poly k 2) (X 1) :=
    (MvPolynomial.prime_X (R := k) (i := (0 : Fin 2))).irreducible.isRelPrime_iff_not_dvd.mpr
      (by rw [MvPolynomial.X_dvd_X]; decide)
  intro p hp hq
  have sub : I ≤ Ideal.span {p} := Ideal.span_le.mpr (by
    intro g hg
    rcases (show g = F ∨ g = G by simpa using hg) with rfl | rfl
    · exact Ideal.mem_span_singleton.mpr hp
    · exact Ideal.mem_span_singleton.mpr hq)
  exact (coords.pow (m := a) (n := b)) (Ideal.mem_span_singleton.mp (sub ha)) (Ideal.mem_span_singleton.mp (sub hb))

/-- This includes quadrics with repeated roots; only common roots matter. -/
theorem binaryQuadrics_linearSyzygy {F G A B : Poly k 2} (hf : F.IsHomogeneous 2) (hg : G.IsHomogeneous 2)
    (noZero : ∀ x : Vec k 2, eval x F = 0 → eval x G = 0 → x = 0)
    (hb : B.totalDegree ≤ 1) (eq : A*F + B*G = 0) : A = 0 ∧ B = 0 := by
  have rel := binaryForms_relPrime F G noZero
  have nf : F ≠ 0 := by
    intro hz
    have unit : IsUnit G := rel (hz ▸ dvd_zero G) (dvd_refl G)
    have val : eval (0 : Vec k 2) G = 0 := by
      simpa using hg.eval_smul (0:k) (0 : Vec k 2)
    exact (isUnit_iff_ne_zero.mp (unit.map (eval (0 : Vec k 2)))) val
  have div : F ∣ B*G := by
    rw [show B*G = -(A*F) by linear_combination eq]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  have zero : B = 0 := by
    by_contra nz
    have le := totalDegree_le_of_dvd_of_isDomain (rel.dvd_of_dvd_mul_right div) nz
    rw [hf.totalDegree nf] at le
    omega
  exact ⟨(mul_eq_zero.mp (show A*F = 0 by simpa [zero] using eq)).resolve_right nf,zero⟩

end DimensionGrowth
