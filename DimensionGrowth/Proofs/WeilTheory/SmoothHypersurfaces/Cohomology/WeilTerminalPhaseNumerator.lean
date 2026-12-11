/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBihomogeneousPhaseEquation

/-! Homogenized numerator on the resolved two-coordinate charts. Its
spatial derivatives retain the derivatives of the leading form over a
vanishing original spatial coordinate. -/
@[expose] public noncomputable section
open AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] {m : ℕ}

def terminalMonomial (a b : ℕ) : Poly R (m+2) :=
  X (0 : Fin (m+2)) ^ a * X (Fin.succ (0 : Fin (m+1))) ^ b

def terminalSpatialVector (i : Fin (m+1)) (Z : Poly R (m+2)) : Fin (m+2) → Poly R (m+2) :=
  Fin.cons Z (i.insertNth 1 (fun j ↦ X j.succ.succ))

def terminalNumerator (i : Fin (m+1)) (F : Poly R (m+1)) (d : ℕ) (Z : Poly R (m+2)) : Poly R (m+2) :=
  aeval (R := R) (terminalSpatialVector i Z) (familyNumerator F d)

theorem terminalMonomial_freePartial (a b : ℕ) (j : Fin m) :
    pderiv j.succ.succ (terminalMonomial (R := R) a b) = 0 := by
  have neq : (1 : Fin (m+2)) ≠ j.succ.succ := fun h ↦ j.succ_ne_zero (Fin.succ_inj.mp h.symm)
  simp [terminalMonomial,Derivation.leibniz_pow,pderiv_X,neq]

variable {K : Type} [Field K]

/-- A monomial vanishing at the point has zero derivative in any coordinate
which is nonzero there. -/
theorem terminalMonomial_unitPartial (a b : ℕ) (y : Vec K (m+2)) (j : Fin (m+2))
    (unit : y j ≠ 0) (van : eval y (terminalMonomial a b) = 0) :
    eval y (pderiv j (terminalMonomial a b)) = 0 := by
  let s : Fin (m+2) := (0 : Fin (m+1)).succ
  have ne : s ≠ 0 := Fin.succ_ne_zero _
  change eval y (X 0 ^ a * X s ^ b) = 0 at van
  rw [map_mul,map_pow,map_pow,eval_X,eval_X] at van
  by_cases atZero : j = 0
  · subst j
    have other := (mul_eq_zero.mp van).resolve_left (pow_ne_zero _ unit)
    change eval y (pderiv 0 (X 0 ^ a * X s ^ b)) = 0
    have dh : pderiv 0 ((X s : Poly K (m+2)) ^ b) = 0 := by
      simp [Derivation.leibniz_pow,pderiv_X,ne]
    rw [pderiv_mul,dh,mul_zero,add_zero,map_mul]
    rw [show eval y ((X s : Poly K (m+2)) ^ b) = 0 by simpa only [map_pow,eval_X] using other, mul_zero]
  · by_cases atOne : j = s
    · subst j
      have other := (mul_eq_zero.mp van).resolve_right (pow_ne_zero _ unit)
      change eval y (pderiv s (X 0 ^ a * X s ^ b)) = 0
      simp [Derivation.leibniz_pow,pderiv_X,Ne.symm ne,other]
    · change eval y (pderiv j (X 0 ^ a * X s ^ b)) = 0
      simp [Derivation.leibniz_pow,pderiv_X,Ne.symm atZero,Ne.symm atOne]

private theorem terminalVector_eval (i : Fin (m+1)) (Z P : Poly R (m+2)) (y : Vec R (m+2)) :
    eval y (aeval (R := R) (terminalSpatialVector i Z) P) =
      eval (Fin.cons (eval y Z) (i.insertNth 1 (fun j ↦ y j.succ.succ))) P := by
  have h : (aeval (R := R) y).comp (aeval (R := R) (terminalSpatialVector i Z)) =
      aeval (R := R) (Fin.cons (eval y Z) (i.insertNth 1 (fun j ↦ y j.succ.succ))) := by
    ext l
    cases l using Fin.cases with
    | zero => simp [terminalSpatialVector]
    | succ l =>
      obtain rfl | ⟨j,rfl⟩ := Fin.eq_self_or_eq_succAbove i l <;> simp [terminalSpatialVector]
  exact DFunLike.congr_fun h P

private theorem terminalVector_freePartial (i : Fin (m+1)) (a b : ℕ)
    (P : Poly R (m+2)) (j : Fin m) :
    pderiv j.succ.succ (aeval (R := R) (terminalSpatialVector i (terminalMonomial (R := R) a b)) P) =
      aeval (R := R) (terminalSpatialVector i (terminalMonomial (R := R) a b)) (pderiv (i.succAbove j).succ P) := by
  rw [pderiv_aeval,Fin.sum_univ_succ,Fin.sum_univ_succAbove _ i]
  simp [terminalSpatialVector, terminalMonomial_freePartial,pderiv_X,Pi.single_apply]

theorem terminalNumerator_unitPartial (i : Fin (m+1)) (F : Poly K (m+1)) (d a b : ℕ)
    (y : Vec K (m+2)) (j : Fin (m+2)) (toric : j = 0 ∨ j = (0 : Fin (m+1)).succ)
    (unit : y j ≠ 0) (van : eval y (terminalMonomial a b) = 0) :
    eval y (pderiv j (terminalNumerator i F d (terminalMonomial a b))) = 0 := by
  have ne (l : Fin m) : j ≠ l.succ.succ := by
    rcases toric with rfl | rfl
    · exact Ne.symm (Fin.succ_ne_zero _)
    · exact fun h ↦ l.succ_ne_zero (Fin.succ_inj.mp h.symm)
  rw [terminalNumerator,pderiv_aeval,Fin.sum_univ_succ,Fin.sum_univ_succAbove _ i]
  have ne' (l : Fin m) : l.succ.succ ≠ j := (ne l).symm
  simp [terminalSpatialVector,terminalMonomial_unitPartial a b y j unit van,pderiv_X,ne']

theorem terminalNumerator_transverse (k : Type) [Field k] [IsAlgClosed K] [Algebra k K]
    (i : Fin (m+1)) (F : Poly K (m+1)) (d a b : ℕ) (deg : F.totalDegree ≤ d+1)
    (good : Spec.map (CommRingCat.ofHom (coefficients k (m+1) (d+1) F).toRingHom)
      (IsLocalRing.closedPoint K) ∈ parameterOpen k m d)
    (y : Vec K (m+2)) (van : eval y (terminalMonomial a b) = 0)
    (zero : eval y (terminalNumerator i F (d+1) (terminalMonomial a b)) = 0) :
    ∃ j : Fin m, eval y (pderiv j.succ.succ (terminalNumerator i F (d+1) (terminalMonomial a b))) ≠ 0 := by
  rw [terminalNumerator, terminalVector_eval,van] at zero
  obtain ⟨l,ne,hit⟩ := transverseHomogenizedDirection k m d F deg good
    (i.insertNth 1 (fun j ↦ y j.succ.succ)) i (by simp) zero
  obtain rfl | ⟨j,rfl⟩ := Fin.eq_self_or_eq_succAbove i l
  · exact (ne rfl).elim
  · refine ⟨j,?_⟩
    rwa [terminalNumerator,terminalVector_freePartial,terminalVector_eval,van]

end DimensionGrowth.WeilDeformation
