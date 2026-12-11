/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootTransition
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootChart

/-! The original affine Artin–Schreier equation on a finite-root overlap
differs from the displayed projective chart equation by a unit. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R B : Type} [CommRing R] [CommRing B] {m : ℕ} (φ : R →+* B)

private theorem familyNumerator_evalOne {n : ℕ} (F : Poly R n) (d : ℕ) (deg : F.totalDegree ≤ d) (v : Vec B n) :
    eval₂ φ (Fin.cons 1 v) (familyNumerator F d) = eval₂ φ v F := by
  have sum : ∑ t ∈ Finset.range (d+1), homogeneousComponent t F = F := by
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ deg)),sum_homogeneousComponent]
    intro i _ h
    exact homogeneousComponent_eq_zero _ _ (by simpa [Nat.lt_succ_iff] using h)
  simp only [familyNumerator,eval₂_sum,eval₂_mul,eval₂_pow,eval₂_X,Fin.cons_zero,one_pow,one_mul]
  have hom : (eval₂Hom φ (Fin.cons (1:B) v)).comp (rename Fin.succ).toRingHom = eval₂Hom φ v := by
    ext <;> simp
  simp_rw [show ∀ f : Poly R n, eval₂ φ (Fin.cons (1:B) v) (rename Fin.succ f) = eval₂ φ v f from DFunLike.congr_fun hom]
  rw [← MvPolynomial.eval₂_sum,sum]

private theorem evalPivot₂ (a : Fin (m+1)) (y z : B) (x : Vec B m) (P : Poly R (m+2)) :
    eval₂Hom φ (Fin.cons y (Fin.cons z x)) (aeval (R:=R) (finiteRootPivot (R:=R) a) P) =
      eval₂ φ (Fin.cons z (a.insertNth 1 x)) P := by
  have eq : (eval₂Hom φ (Fin.cons y (Fin.cons z x))).comp (aeval (R:=R) (finiteRootPivot (R:=R) a)).toRingHom =
      eval₂Hom φ (Fin.cons z (a.insertNth 1 x)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro l
      cases l using Fin.cases with
      | zero => simp [finiteRootPivot]
      | succ l => obtain rfl | ⟨l,rfl⟩ := Fin.eq_self_or_eq_succAbove a l <;> simp [finiteRootPivot]
  exact DFunLike.congr_fun eq P

/-- Scaling a homogeneous numerator by an invertible coordinate over any test ring. -/
theorem familyNumerator_scale {n : ℕ} (F : Poly R n) (d : ℕ) (deg : F.totalDegree ≤ d) (z : Bˣ) (v : Vec B n) :
    eval₂ φ (Fin.cons (z:B) v) (familyNumerator F d) = (z:B)^d * eval₂ φ (z⁻¹ • v) F := by
  have scale : Fin.cons (z:B) v = (z:B) • Fin.cons (1:B) (z⁻¹ • v) := by
    funext l
    cases l using Fin.cases <;> simp [Pi.smul_apply,Units.smul_def]
  rw [scale,← MvPolynomial.eval_map,((familyNumerator_homogeneous F d).map φ).eval_smul,MvPolynomial.eval_map,
    familyNumerator_evalOne φ F d deg]

def finiteRootAffinePolynomial (F : Poly R (m+1)) (q : ℕ) : Poly (Poly R (m+1)) 1 :=
  X 0^(q+1)-X 0-C F

/-- In every test ring on D(z), including its universal localization,
both affine presentations define exactly the same closed ideal. -/
theorem finiteRootEquation_overlap (a : Fin (m+1)) (F : Poly R (m+1)) (d q : ℕ) (deg : F.totalDegree ≤ d)
    (z : Bˣ) (x : Vec B m) (y : B) :
    eval₂Hom φ (Fin.cons y (Fin.cons (z:B) x)) (finiteRootEquation a F d q) =
      (z:B)^d * finiteRootTestMap φ (z⁻¹ • a.insertNth 1 x) y (finiteRootAffinePolynomial F q) := by
  change eval₂ φ _ _ = _
  simp only [finiteRootEquation,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,Fin.cons_zero,Fin.cons_succ]
  rw [show eval₂ φ _ _ = _ from evalPivot₂ φ a y (z:B) x (familyNumerator F d),familyNumerator_scale φ F d deg]
  simp [finiteRootTestMap,finiteRootAffinePolynomial,mul_sub]

end DimensionGrowth.WeilDeformation
