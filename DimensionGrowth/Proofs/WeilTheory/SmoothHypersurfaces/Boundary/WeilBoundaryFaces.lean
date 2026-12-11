/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilTerminalTransverseCharts

/-! Relative smoothness of every intersection with coordinate boundary
components on the two kinds of terminal toric chart. -/
@[expose] public noncomputable section
open MvPolynomial Algebra
namespace DimensionGrowth.WeilDeformation

inductive BoundaryFace | plane | first | second | origin

namespace BoundaryFace

abbrev dim : BoundaryFace → ℕ
  | .plane => 2
  | .first | .second => 1
  | .origin => 0

def restrict (A : Type) [CommRing A] (j : BoundaryFace) : Poly A 2 →ₐ[A] Poly A j.dim :=
  match j with
  | .plane => AlgHom.id A _
  | .first => aeval ![(0 : Poly A 1), X 0]
  | .second => aeval ![(X 0 : Poly A 1), 0]
  | .origin => aeval (fun _ ↦ 0)

end BoundaryFace

/-- Relative smoothness of the scheme-theoretic inverse images on the
plane, both axes, and their intersection. -/
def smoothBoundaryFaces (R : Type) [CommRing R] {A : Type} [CommRing A] [Algebra R A]
    (J : Ideal (Poly A 2)) : Prop :=
  ∀ j : BoundaryFace, Algebra.Smooth R (Poly A j.dim ⧸ J.map (j.restrict A).toRingHom)

private theorem smoothEmpty (R : Type) [CommRing R] (n : ℕ) :
    Algebra.Smooth R (Poly R n ⧸ Ideal.span {(-1 : Poly R n)}) := by
  let B := Poly R n ⧸ Ideal.span {(-1 : Poly R n)}
  have : Subsingleton B := Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr isUnit_neg_one)
  let Z := Localization.Away (0 : R)
  have : Subsingleton Z := IsLocalization.subsingleton (M := Submonoid.powers (0 : R)) (Submonoid.mem_powers 0)
  exact Algebra.Smooth.of_equiv (show Z ≃ₐ[R] B from default)

private theorem smoothAxisPoint (R : Type) [CommRing R] :
    Algebra.Smooth R (Poly R 1 ⧸ Ideal.span {(X 0 : Poly R 1)-1}) := by
  let e := uniqueAlgEquiv R (Fin 1)
  let g := Polynomial.X-Polynomial.C (1 : R)
  have eq : e ((X 0 : Poly R 1)-1) = g := by simp [e,g,uniqueAlgEquiv]
  let q := Ideal.quotientEquivAlg (Ideal.span {(X 0 : Poly R 1)-1}) (Ideal.span {g}) e
    (by rw [Ideal.map_span,Set.image_singleton]; exact congrArg (fun v ↦ Ideal.span {v}) eq.symm)
  exact Algebra.Smooth.of_equiv ((Polynomial.quotientSpanXSubCAlgEquiv (1 : R)).symm.trans q.symm)

set_option maxHeartbeats 600000 in
/-- Every intersection of coordinate boundary components in the primitive
unit model is relatively smooth over the coefficient algebra. -/
theorem primitiveBoundaryFaces (k R : Type) [Field k] [CommRing R] [Algebra k R]
    (a b : ℕ) (cop : a.Coprime b) :
    smoothBoundaryFaces R (Ideal.span {(X 0 : Poly R 2)^a*(X 1)^b-1}) := by
  have axes := primitiveBoundaryAxes (R := R) a b cop
  intro j
  rw [Ideal.map_span,Set.image_singleton]
  cases j with
  | plane =>
    change Algebra.Smooth R (Poly R 2 ⧸ Ideal.span {(X 0 : Poly R 2)^a*(X 1)^b-1})
    have := primitiveBoundarySmoothOver k R a b cop
    have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R := R)
      (S := Poly R 2 ⧸ Ideal.span {(X 0 : Poly R 2)^a*(X 1)^b-1}) 1
    infer_instance
  | first =>
    change Algebra.Smooth R (Poly R 1 ⧸ Ideal.span {aeval ![(0 : Poly R 1), X 0] _})
    rw [axes.1]
    by_cases h : a = 0
    · rw [ite_eq_left h]; exact smoothAxisPoint R
    · rw [ite_eq_right h]; exact smoothEmpty R 1
  | second =>
    change Algebra.Smooth R (Poly R 1 ⧸ Ideal.span {aeval ![(X 0 : Poly R 1), 0] _})
    rw [axes.2.1]
    by_cases h : b = 0
    · rw [ite_eq_left h]; exact smoothAxisPoint R
    · rw [ite_eq_right h]; exact smoothEmpty R 1
  | origin =>
    change Algebra.Smooth R (Poly R 0 ⧸ Ideal.span {aeval (fun _ : Fin 2 ↦ (0 : Poly R 0)) _})
    have z : a ≠ 0 ∨ b ≠ 0 := by by_contra! h; obtain ⟨rfl,rfl⟩ := h; simp at cop
    have val : aeval (fun _ : Fin 2 ↦ (0 : Poly R 0)) ((X 0 : Poly R 2)^a*(X 1)^b-1) = -1 := by
      rcases z with h | h <;> simp [zero_pow,h]
    rw [val]
    exact smoothEmpty R 0

/-- The transverse parameter remains free in the base of every
coordinate face, so both orientations give relatively smooth schemes. -/
theorem transverseBoundaryFaces (R : Type) [CommRing R] (a b : ℕ) :
    let t : Poly (Polynomial R) 2 := C Polynomial.X
    let M : Poly (Polynomial R) 2 := X 0^a*X 1^b
    smoothBoundaryFaces R (Ideal.span {t-M}) ∧ smoothBoundaryFaces R (Ideal.span {t*M-1}) := by
  intro t M
  let N : Poly R 2 := X 0^a*X 1^b
  have smooth (j : BoundaryFace) := transverseParametricSmooth R (j.restrict R N)
  have eq (j : BoundaryFace) : (j.restrict (Polynomial R)) M = map Polynomial.C (j.restrict R N) := by
    cases j <;> simp [BoundaryFace.restrict,M,N,AlgHom.id_apply]
  have ct (j : BoundaryFace) : (j.restrict (Polynomial R)) t = C Polynomial.X :=
    (j.restrict (Polynomial R)).commutes _
  constructor <;> intro j <;> rw [Ideal.map_span,Set.image_singleton]
  · change Algebra.Smooth R (Poly (Polynomial R) j.dim ⧸ Ideal.span {j.restrict _ (t-M)})
    rw [map_sub,eq,ct]
    exact (smooth j).1
  · change Algebra.Smooth R (Poly (Polynomial R) j.dim ⧸ Ideal.span {j.restrict _ (t*M-1)})
    rw [map_sub,map_mul,map_one,eq,ct]
    exact (smooth j).2

end DimensionGrowth.WeilDeformation
