/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Divisibility.DivisibilityResultant
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Residual points of a pencil through a smooth point of an integral
hypersurface. The certificate is in the coordinates of the quotient by
the centre, so further exceptional sets can be avoided in the same fibre. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n r : ℕ}

/-- The pure-power coefficient of a form is its value at the
corresponding coordinate point. -/
theorem projectionPencil_axisCoefficient [Infinite k] {F : Poly k (n+1)}
    (hom : F.IsHomogeneous r) :
    F.coeff (Finsupp.single 0 r) = eval (Pi.single 0 1) F := by
  classical
  let Q := finSuccEquiv k n F
  let e : Vec k (n+1) := Pi.single 0 1
  have eq : Q.map (eval (0 : Vec k n)) = Polynomial.C (eval e F) * Polynomial.X^r := by
    apply Polynomial.funext
    intro a
    have line : Fin.cons a (0 : Vec k n) = a • e := by
      ext i
      cases i using Fin.cases <;> simp [e,Fin.succ_ne_zero]
    rw [←eval_eq_eval_mv_eval',line,hom.eval_smul]
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    exact mul_comm ..
  have h := congrArg (fun f : Polynomial k ↦ f.coeff r) eq
  have exp : (0 : Fin n →₀ ℕ).cons r = Finsupp.single 0 r := by
    ext i
    cases i using Fin.cases <;> simp [Fin.succ_ne_zero]
  simpa only [Polynomial.coeff_map,eval_zero,constantCoeff_eq, Q, finSuccEquiv_coeff_coeff, exp,
    Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_self,mul_one] using h

/-- At a smooth coordinate point of a degree-(r+1) hypersurface
the head variable has degree exactly r. -/
theorem projectionPencil_axisDegree [Infinite k] {F : Poly k (n+1)}
    (hom : F.IsHomogeneous (r+1)) (on : eval (Pi.single 0 1) F = 0)
    (smooth : ∃ j, eval (Pi.single 0 1) (pderiv j F) ≠ 0) : F.degreeOf 0 = r := by
  classical
  obtain ⟨j,hj⟩ := smooth
  have nonzero := (projectionPencil_axisCoefficient (r:=r) hom.pderiv).trans_ne hj
  rw [coeff_pderiv] at nonzero
  have lower := monomial_le_degreeOf 0 (mem_support_iff.mpr (left_ne_zero_of_mul nonzero))
  have top : F.coeff (Finsupp.single 0 (r+1)) = 0 := (projectionPencil_axisCoefficient hom).trans on
  apply Nat.le_antisymm _ (by simpa only [Finsupp.add_apply,Finsupp.single_eq_same] using
    ((Nat.le_add_right r ((Finsupp.single j 1 : Fin (n+1) →₀ ℕ) 0)).trans (by simpa using lower)))
  have upper := (degreeOf_le_totalDegree F 0).trans hom.totalDegree_le
  by_contra! bad
  have eq : (finSuccEquiv k n F).natDegree = r+1 := (natDegree_finSuccEquiv F).trans (by omega)
  have h := hom.finSuccEquiv_coeff_isHomogeneous (r+1) 0 (by omega)
  have const := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h.totalDegree_le)
  have exp : (0 : Fin n →₀ ℕ).cons (r+1) = Finsupp.single 0 (r+1) := by
    ext i
    cases i using Fin.cases <;> simp [Fin.succ_ne_zero]
  rw [finSuccEquiv_coeff_coeff,exp,top,map_zero] at const
  have zero := Polynomial.leadingCoeff_eq_zero.mp (show (finSuccEquiv k n F).leadingCoeff = 0 by
    rw [Polynomial.leadingCoeff,eq,const])
  simp [zero] at eq

/-- Off one explicit principal closed set, every fibre has as many
distinct geometric roots as the degree in the head coordinate. -/
theorem projectionPencil_distinctRoots [IsAlgClosed k] [CharZero k] {F : Poly k (n+1)}
    (irr : Irreducible F) (positive : 0 < F.degreeOf 0) :
    ∃ D : Poly k n, D ≠ 0 ∧ ∀ y : Vec k n, eval y D ≠ 0 →
      ∃ T : Finset k, T.card = F.degreeOf 0 ∧ ∀ a : k, a ∈ T ↔ eval (Fin.cons a y) F = 0 := by
  classical
  let Q := finSuccEquiv k n F
  have ir : Irreducible Q := (MulEquiv.irreducible_iff (finSuccEquiv k n).toMulEquiv).mpr irr
  have hd : Q.natDegree ≠ 0 := (natDegree_finSuccEquiv F).trans_ne positive.ne'
  have nd := Polynomial.derivative_ne_zero.mpr hd
  have rel : IsRelPrime Q Q.derivative := ir.isRelPrime_iff_not_dvd.mpr fun h ↦
    (Polynomial.natDegree_derivative_lt hd).not_ge (Polynomial.natDegree_le_of_dvd h nd)
  let D := Q.leadingCoeff * Q.resultant Q.derivative
  refine ⟨D,mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ir.ne_zero)
    (resultant_ne_zero_of_relPrime ir.ne_zero rel),?_⟩
  intro y good
  change eval y (Q.leadingCoeff * Q.resultant Q.derivative) ≠ 0 at good
  rw [map_mul] at good
  let g := Q.map (eval y)
  have dg : g.natDegree = Q.natDegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (left_ne_zero_of_mul good)
  have ng : g≠0 := fun z ↦ hd (dg.symm.trans (z ▸ Polynomial.natDegree_zero))
  have res : g.resultant g.derivative ≠ 0 := by
    change (Q.map (eval y)).resultant (Q.map (eval y)).derivative ≠ 0
    rw [Polynomial.derivative_map]
    have dd : (Q.derivative.map (eval y)).natDegree = Q.derivative.natDegree := by
      rw [←Polynomial.derivative_map,Polynomial.natDegree_derivative,Polynomial.natDegree_derivative,dg]
    rw [dd,dg,Polynomial.resultant_map_map]
    exact right_ne_zero_of_mul good
  have sep : g.Separable := by
    by_contra h
    exact res (Polynomial.resultant_eq_zero_iff.mpr ⟨.inl ng,h⟩)
  refine ⟨g.roots.toFinset,?_,fun a ↦ ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots sep),
      IsAlgClosed.card_roots_eq_natDegree,dg,natDegree_finSuccEquiv]
  · rw [Multiset.mem_toFinset,Polynomial.mem_roots ng,eval_eq_eval_mv_eval']
    rfl

end DimensionGrowth
