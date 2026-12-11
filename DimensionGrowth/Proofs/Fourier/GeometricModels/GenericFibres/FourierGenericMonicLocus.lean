/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierGenericFiniteRankStrata
import TauCeti.Algebra.MvPolynomial.Degrees
public import TauCeti.RingTheory.Etale.AdjoinRoot
public import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-! The étale locus of a finite monic presentation has an explicit equation and
a complexity budget uniform in the field and the coefficients. -/

@[expose] public noncomputable section
open Polynomial
namespace DimensionGrowth.Fourier
namespace MonicLocus

/-- Equation cutting out the branch locus of the monic presentation. -/
def discriminantEquation {R : Type*} [CommRing R] (f : R[X]) : R := f.resultant f.derivative

/-- The discriminant equation commutes with specialization even when the
degree of the derivative drops in the residue field. -/
theorem map_equation {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {f : R[X]} (hf : f.Monic) :
    φ (discriminantEquation f) = discriminantEquation (f.map φ) := by
  rw [discriminantEquation, ← Polynomial.resultant_map_map]
  unfold discriminantEquation
  rw [← Polynomial.derivative_map, ← hf.natDegree_map φ]
  apply (hf.map φ).resultant_of_le
  rw [Polynomial.derivative_map]
  exact Polynomial.natDegree_map_le

theorem unit_iff_separable {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {f : R[X]} (hf : f.Monic) :
    IsUnit (φ (discriminantEquation f)) ↔ (f.map φ).Separable := by
  rw [map_equation φ hf]
  exact Polynomial.isUnit_resultant_iff_isCoprime (hf.map φ)

/-- On any chart where the discriminant equation becomes a unit the entire
root algebra is finite étale; conversely étaleness forces this condition. -/
theorem finiteEtale_iff {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {f : R[X]} (hf : f.Monic) :
    Module.Finite S (AdjoinRoot (f.map φ)) ∧ Algebra.Etale S (AdjoinRoot (f.map φ)) ↔
      IsUnit (φ (discriminantEquation f)) := by
  rw [(hf.map φ).etale_adjoinRoot_iff, unit_iff_separable φ hf]
  exact and_iff_right (hf.map φ).finite_adjoinRoot

/-- Over an algebraically closed field the exceptional values are exactly the
projection of the simultaneous zero locus of the equation and its derivative. -/
theorem specializes_to_zero_iff {R K : Type*} [CommRing R] [Field K] [IsAlgClosed K]
    (φ : R →+* K) {f : R[X]} (hf : f.Monic) :
    φ (discriminantEquation f) = 0 ↔ ∃ t : K,
      (f.map φ).eval t = 0 ∧ (f.derivative.map φ).eval t = 0 := by
  have h := unit_iff_separable φ hf
  rw [isUnit_iff_ne_zero, Polynomial.separable_def,
    Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K (f.map φ) _, Polynomial.derivative_map] at h
  simpa [Polynomial.aeval_def, not_forall, not_or] using not_congr h

variable {k : Type} [Field k] {p b : ℕ}

/-- A parameter polynomial bounds the bad locus with total degree at most
twice the square of the common degree bound. -/
theorem degree_equation (F : Poly k (p+1)) (deg : F.totalDegree ≤ b) :
    (discriminantEquation (MvPolynomial.finSuccEquiv k p F)).totalDegree ≤ 2*b*b := by
  let f := MvPolynomial.finSuccEquiv k p F
  have co (j : ℕ) : (f.coeff j).totalDegree ≤ b := by
    by_cases z : f.coeff j = 0
    · simp [z]
    · exact (Nat.le_add_right ..).trans ((MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le F j z).trans deg)
  have dc (j : ℕ) : (f.derivative.coeff j).totalDegree ≤ b := by
    rw [Polynomial.coeff_derivative]
    have c : (j : Poly k p) + 1 = MvPolynomial.C ((j+1 : ℕ) : k) := by simp
    exact (MvPolynomial.totalDegree_mul ..).trans (by rw [c, MvPolynomial.totalDegree_C, Nat.add_zero]; exact co (j+1))
  have df : f.natDegree ≤ b := by
    simpa only [f, MvPolynomial.natDegree_finSuccEquiv] using
      (MvPolynomial.degreeOf_le_totalDegree F 0).trans deg
  have dd := (Polynomial.natDegree_derivative_le f).trans (Nat.sub_le ..)
  refine le_trans (b := (f.natDegree + f.derivative.natDegree)*b) ?_
    (Nat.mul_le_mul_right _ (by omega))
  change (f.sylvester f.derivative f.natDegree f.derivative.natDegree).det.totalDegree ≤ _
  refine (MvPolynomial.totalDegree_det_le (M := f.sylvester f.derivative f.natDegree f.derivative.natDegree) (d := b) ?_).trans_eq (by simp only [Fintype.card_fin])
  intro i j
  cases j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split
    · exact dc _
    · simp
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split
    · exact co _
    · simp

/-- Parameter points at which the root scheme has separable fibre. -/
def good (F : Poly k (p+1)) : Set (Vec k p) :=
  {z | MvPolynomial.eval z (discriminantEquation (MvPolynomial.finSuccEquiv k p F)) ≠ 0}

theorem good_complexity {F : Poly k (p+1)} (deg : F.totalDegree ≤ b) :
    complexity (good F) (p + (2*b*b+1) + 1) := by
  let D := discriminantEquation (MvPolynomial.finSuccEquiv k p F)
  let chart : Chart k p := ⟨[],[D]⟩
  have h : chart.bounded (2*b*b+1) := by
    refine ⟨by simp [chart], ?_⟩
    intro f hf
    have eq : f = D := by simpa [chart] using hf
    exact eq ▸ (degree_equation F deg).trans (by omega)
  simpa [chart, Chart.carrier, D, good] using Chart.complexity_carrier h

end MonicLocus
end DimensionGrowth.Fourier
