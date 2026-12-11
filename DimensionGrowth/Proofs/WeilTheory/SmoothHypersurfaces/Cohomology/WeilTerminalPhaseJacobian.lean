/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilTerminalPhaseNumerator

/-! Tangent directions on Deligne's Euclidean charts at points above the
intersection of the two original hyperplanes at infinity. -/
@[expose] public noncomputable section
open AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} {R : Type} [CommRing R] {K : Type} [Field K]

/-- The two strict equations after removing the common coordinate monomial. -/
def terminalPhaseEquation (flipped : Bool) (H M W : Poly R (m+2)) (r : ℕ) : Poly R (m+2) :=
  if flipped then M * (1 - W^r) - H else (1 - W^r) - H*M

/-- At a point over the original spatial infinity, a nonvanishing primitive
monomial is a single coordinate, and this coordinate is nonzero there. -/
theorem terminalMonomial_unit_coordinate (a b c e : ℕ) (cop : a.Coprime b)
    (y : Vec K (m+2)) (zero : eval y (terminalMonomial c e) = 0)
    (unit : eval y (terminalMonomial a b) ≠ 0) :
    ∃ j : Fin (m+2), (j = 0 ∨ j = (0 : Fin (m+1)).succ) ∧
      y j ≠ 0 ∧ (terminalMonomial (R := K) a b : Poly K (m+2)) = X j := by
  let s : Fin (m+2) := (0 : Fin (m+1)).succ
  change eval y (X 0 ^ c * X s ^ e) = 0 at zero
  change eval y (X 0 ^ a * X s ^ b) ≠ 0 at unit
  simp only [map_mul,map_pow,eval_X] at zero unit
  rcases mul_eq_zero.mp zero with hz | hs
  · have vanish : y 0 = 0 := by by_contra h; exact pow_ne_zero c h hz
    have ha : a = 0 := by by_contra h; exact unit (by simp [vanish,zero_pow h])
    subst a
    have hb : b = 1 := by simpa using cop
    subst b
    exact ⟨s,Or.inr rfl,by simpa using unit,by simp [terminalMonomial,s]⟩
  · have vanish : y s = 0 := by by_contra h; exact pow_ne_zero e h hs
    have hb : b = 0 := by by_contra h; exact unit (by simp [vanish,zero_pow h])
    subst b
    have ha : a = 1 := by simpa using cop
    subst a
    exact ⟨0,Or.inl rfl,by simpa using unit,by simp [terminalMonomial]⟩

theorem terminalPhase_transverse (k : Type) [Field k] [IsAlgClosed K] [Algebra k K]
    (i : Fin (m+1)) (F : Poly K (m+1)) (d r : ℕ) (positive : 0 < r)
    (deg : F.totalDegree ≤ d+1)
    (good : Spec.map (CommRingCat.ofHom (coefficients k (m+1) (d+1) F).toRingHom)
      (IsLocalRing.closedPoint K) ∈ parameterOpen k m d)
    (a b c e s t : ℕ) (cop : a.Coprime b) (flipped : Bool) (y : Vec K (m+2))
    (vz : eval y (terminalMonomial c e) = 0) (vw : eval y (terminalMonomial s t) = 0)
    (on : eval y (terminalPhaseEquation flipped
      (terminalNumerator i F (d+1) (terminalMonomial c e)) (terminalMonomial a b) (terminalMonomial s t) r) = 0) :
    ∃ j : Fin (m+2), eval y (pderiv j (terminalPhaseEquation flipped
      (terminalNumerator i F (d+1) (terminalMonomial c e)) (terminalMonomial a b) (terminalMonomial s t) r)) ≠ 0 ∧
      (y j ≠ 0 ∨ ∃ l : Fin m, j = l.succ.succ) := by
  let H := terminalNumerator i F (d+1) (terminalMonomial c e) (m := m)
  let M : Poly K (m+2) := terminalMonomial a b
  let W : Poly K (m+2) := terminalMonomial s t
  change eval y (terminalPhaseEquation flipped H M W r) = 0 at on
  change eval y W = 0 at vw
  change ∃ j, eval y (pderiv j (terminalPhaseEquation flipped H M W r)) ≠ 0 ∧ _ at ⊢
  have one : eval y (1-W^r) = 1 := by simp [vw,zero_pow (Nat.ne_of_gt positive)]
  by_cases zero : eval y H = 0
  · cases flipped with
    | false => simp [terminalPhaseEquation,one,zero] at on
    | true =>
      obtain ⟨l,nonzero⟩ := terminalNumerator_transverse k i F d c e deg good y vz zero
      refine ⟨l.succ.succ,?_,Or.inr ⟨l,rfl⟩⟩
      have dw : eval y (pderiv l.succ.succ W) = 0 := by simp [W,terminalMonomial_freePartial]
      have dm : pderiv l.succ.succ M = 0 := terminalMonomial_freePartial a b l
      change eval y (pderiv l.succ.succ H) ≠ 0 at nonzero
      simp [terminalPhaseEquation,dm,dw,nonzero]
  · have unit : eval y M ≠ 0 := by
      intro h
      cases flipped <;> simp [terminalPhaseEquation,h,one,zero] at on
    obtain ⟨j,toric,unit,M_eq⟩ := terminalMonomial_unit_coordinate a b c e cop y vz unit
    refine ⟨j,?_,Or.inl unit⟩
    change M = X j at M_eq
    have dh : eval y (pderiv j H) = 0 := terminalNumerator_unitPartial i F _ c e y j toric unit vz
    have dw := terminalMonomial_unitPartial s t y j unit vw
    change eval y (pderiv j W) = 0 at dw
    cases flipped <;> simp [terminalPhaseEquation,M_eq,dh,dw,one,zero]
end DimensionGrowth.WeilDeformation
