/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootJacobianSmoothness

/-! The finite-root chart above spatial infinity in Deligne's family.
The normalized spatial pivot is one. The first two affine coordinates
are the finite root and the spatial homogenizing coordinate. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Algebra
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {m : ℕ}

/-- The spatial projective vector with its chosen nonzero coordinate
set to one. -/
def finiteRootPivot (a : Fin (m+1)) : Fin (m+2) → Poly R (m+2) :=
  Fin.cons (X (Fin.succ (0:Fin (m+1)))) (a.insertNth 1 fun j : Fin m ↦ X j.succ.succ)

/-- Pull back the two homogeneous vectors on the finite-root chart. -/
def finiteRootEquation (a : Fin (m+1)) (F : Poly R (m+1)) (d q : ℕ) : Poly R (m+2) :=
  (X (Fin.succ (0:Fin (m+1))))^d*((X 0)^(q+1)-X 0) - aeval (R:=R) (finiteRootPivot (R:=R) a) (familyNumerator F d)

theorem finiteRootEquation_bihomogeneous (a : Fin (m+1)) (F : Poly R (m+1)) (d q : ℕ) :
    eval₂ (aeval (R:=R) (finiteRootPivot (R:=R) a)).toRingHom ![1,X 0] (biprojectivePhaseEquation F d q) = finiteRootEquation a F d q := by
  simp [biprojectivePhaseEquation,finiteRootEquation,finiteRootPivot,eval₂_mul,eval₂_sub,eval₂_pow]

private theorem eval_pivot (a : Fin (m+1)) (y z : R) (x : Fin m → R) (P : Poly R (m+2)) :
    eval (Fin.cons y (Fin.cons z x)) (aeval (R:=R) (finiteRootPivot (R:=R) a) P) = eval (Fin.cons z (a.insertNth 1 x)) P := by
  have e : (aeval (R:=R) (Fin.cons y (Fin.cons z x))).comp (aeval (R:=R) (finiteRootPivot (R:=R) a)) = aeval (R:=R) (Fin.cons z (a.insertNth 1 x)) := by
    ext l
    cases l using Fin.cases with
    | zero => simp [finiteRootPivot]
    | succ l =>
      obtain rfl | ⟨l,rfl⟩ := Fin.eq_self_or_eq_succAbove a l <;> simp [finiteRootPivot]
  exact DFunLike.congr_fun e P

private theorem pderiv_pivot (a : Fin (m+1)) (j : Fin m) (P : Poly R (m+2)) :
    pderiv j.succ.succ (aeval (R:=R) (finiteRootPivot (R:=R) a) P) = aeval (R:=R) (finiteRootPivot (R:=R) a) (pderiv (a.succAbove j).succ P) := by
  have ne : (1 : Fin (m+2)) ≠ j.succ.succ := fun h ↦ j.succ_ne_zero (Fin.succ_inj.mp h.symm)
  rw [pderiv_aeval,Fin.sum_univ_succ,Fin.sum_univ_succAbove _ a]
  simp [finiteRootPivot,pderiv_X,Pi.single_apply,Fin.succ_inj,ne]

theorem finiteRootEquation_partial (a : Fin (m+1)) (F : Poly R (m+1)) (d q : ℕ) (j : Fin m) :
    pderiv j.succ.succ (finiteRootEquation a F d q) = -aeval (R:=R) (finiteRootPivot (R:=R) a) (pderiv (a.succAbove j).succ (familyNumerator F d)) := by
  have ne : (1 : Fin (m+2)) ≠ j.succ.succ := fun h ↦ j.succ_ne_zero (Fin.succ_inj.mp h.symm)
  simp [finiteRootEquation,Derivation.leibniz_pow,pderiv_X,pderiv_pivot,ne]

theorem finiteRootEquation_at_boundary (a : Fin (m+1)) (F : Poly R (m+1)) (d q : ℕ) (y : R) (x : Fin m → R) :
    eval (Fin.cons y (Fin.cons 0 x)) (finiteRootEquation a F (d+1) q) =
      -eval (Fin.cons 0 (a.insertNth 1 x)) (familyNumerator F (d+1)) := by
  rw [finiteRootEquation,map_sub,map_mul,map_pow,eval_X,eval_pivot]
  simp

/-- Every geometric point of the actual finite-root face above the
discriminant open belongs to a Jacobian open that keeps both the root
and the spatial boundary coordinate fixed. -/
theorem finiteRootEquation_transverse (k : Type) [Field k] {K : Type} [Field K] [IsAlgClosed K] [Algebra k K]
    (a : Fin (m+1)) (F : Poly K (m+1)) (d q : ℕ) (deg : F.totalDegree ≤ d+1)
    (good : Spec.map (CommRingCat.ofHom (coefficients k (m+1) (d+1) F).toRingHom) (IsLocalRing.closedPoint K) ∈ parameterOpen k m d)
    (y : K) (x : Vec K m) (on : eval (Fin.cons y (Fin.cons 0 x)) (finiteRootEquation a F (d+1) q) = 0) :
    ∃ j : Fin m, eval (Fin.cons y (Fin.cons 0 x)) (pderiv j.succ.succ (finiteRootEquation a F (d+1) q)) ≠ 0 := by
  rw [finiteRootEquation_at_boundary,neg_eq_zero] at on
  obtain ⟨l,ne,der⟩ := transverseHomogenizedDirection k m d F deg good (a.insertNth 1 x) a (by simp) on
  obtain rfl | ⟨j,rfl⟩ := Fin.eq_self_or_eq_succAbove a l
  · exact (ne rfl).elim
  · refine ⟨j,?_⟩
    rwa [finiteRootEquation_partial,map_neg,neg_ne_zero,eval_pivot]

end DimensionGrowth.WeilDeformation
