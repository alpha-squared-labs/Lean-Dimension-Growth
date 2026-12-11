/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Geometry
public import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.Henselian.Basic
import Mathlib.Tactic

/-! Degree bounds for coefficients of polynomial-valued Taylor series,
and the simple-root form of Hensel lifting over their coefficient ring.
The lifting argument uses TauCeti's compatible general Henselian-pair
theorem and Mathlib's completeness of the power series ring. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical Polynomial PowerSeries
namespace DimensionGrowth
namespace PlaneSeries

variable {k : Type*} [Field k]

/-- An affine degree bound for the coefficients through the indicated order. -/
def Bounded (L a n : ℕ) (f : (Poly k 2)⟦X⟧) : Prop :=
  ∀ m ≤ n, (PowerSeries.coeff m f).totalDegree ≤ L*m+a

theorem bounded_C (L n : ℕ) (a : Poly k 2) : Bounded L a.totalDegree n (PowerSeries.C a) := by
  intro m _
  by_cases h : m=0
  · simp [h]
  · simp [PowerSeries.coeff_C,h]

theorem bounded_mul {L a b n : ℕ} {f g : (Poly k 2)⟦X⟧} (hf : Bounded L a n f)
    (hg : Bounded L b n g) : Bounded L (a+b) n (f*g) := by
  intro m hm
  rw [PowerSeries.coeff_mul]
  apply totalDegree_finsetSum_le
  intro ij hij
  have sum := Finset.mem_antidiagonal.mp hij
  apply (totalDegree_mul ..).trans
  have l := hf ij.1 (by omega)
  have r := hg ij.2 (by omega)
  rw [←sum,Nat.mul_add]
  omega

theorem bounded_pow {L a n : ℕ} {f : (Poly k 2)⟦X⟧} (hf : Bounded L a n f) (j : ℕ) :
    Bounded L (j*a) n (f^j) := by
  induction j with
  | zero =>
    simpa only [zero_mul,pow_zero,totalDegree_one,map_one] using bounded_C L n (1 : Poly k 2)
  | succ j ih =>
    simpa only [pow_succ,Nat.succ_mul] using bounded_mul ih hf

/-- Substitution of two series of coordinate degree one preserves the
degree of each coefficient up to the chosen linear growth allowance. -/
theorem bounded_aeval (L n : ℕ) (z : Vec ((Poly k 2)⟦X⟧) 2) (bz : ∀ i, Bounded L 1 n (z i))
    (P : Poly k 2) : Bounded L P.totalDegree n (aeval z P) := by
  intro m hm
  have eq : aeval z P = ∑ e ∈ P.support,
      (algebraMap k (Poly k 2)⟦X⟧ (P.coeff e)) * (z 0)^(e 0) * (z 1)^(e 1) := by
    change eval₂ (algebraMap k (Poly k 2)⟦X⟧) z P = _
    rw [eval₂_eq']
    apply Finset.sum_congr rfl
    intro e _
    rw [Fin.prod_univ_two,mul_assoc]
  rw [eq,map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  have h₀ : Bounded L 0 n (algebraMap k (Poly k 2)⟦X⟧ (P.coeff e)) := by
    simpa only [PowerSeries.algebraMap_apply,MvPolynomial.algebraMap_eq,totalDegree_C] using
      bounded_C L n (MvPolynomial.C (P.coeff e) : Poly k 2)
  have h := bounded_mul (bounded_mul h₀ (bounded_pow (bz 0) (e 0))) (bounded_pow (bz 1) (e 1))
  have size := le_totalDegree he
  rw [Finsupp.sum_fintype] at size <;> simp
  rw [Fin.sum_univ_two] at size
  simpa only [zero_add,mul_one] using (h m hm).trans (by
    simp only [mul_one,zero_add]
    omega : L*m+((0+e 0*1)+e 1*1) ≤ L*m+P.totalDegree)

/-- A simple residue root lifts over a power-series ring over any
commutative ring; no nonzero integers are inverted. -/
theorem lift_simple_root {R : Type*} [CommRing R] (P : R⟦X⟧[X]) {a : R}
    (root : (P.map PowerSeries.constantCoeff).IsRoot a)
    (unit : IsUnit ((P.map PowerSeries.constantCoeff).derivative.eval a)) :
    ∃ z : R⟦X⟧, P.IsRoot z ∧ PowerSeries.constantCoeff z=a := by
  have mem {w : R⟦X⟧} : w ∈ Ideal.span {PowerSeries.X} ↔ PowerSeries.constantCoeff w=0 := by
    rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
  have lift := P.existsUnique_isRoot_sub_mem (J:=Ideal.span {PowerSeries.X}) (a₀:=PowerSeries.C a)
    (by simpa [mem,←Polynomial.eval_map_apply] using root)
    ((PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa [←Polynomial.eval_map_apply] using unit)).map _)
  simpa [mem,sub_eq_zero] using lift.exists

end PlaneSeries
end DimensionGrowth
