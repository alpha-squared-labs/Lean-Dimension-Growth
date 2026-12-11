/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums
public import DimensionGrowth.Statements.Sources
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The degree-one and degree-two cases of the smooth leading form estimate. -/

public noncomputable section
open scoped BigOperators
open MvPolynomial

namespace DimensionGrowth

theorem homogeneous_one {k : Type*} [Field k] {n : ℕ} {F : Poly k n}
    (hF : F.IsHomogeneous 1) : ∃ v : Vec k n, F = linForm v := by
  have h : F ∈ homogeneousSubmodule (Fin n) k 1 := hF
  rw [homogeneousSubmodule_one_eq_span_X, Submodule.mem_span_range_iff_exists_fun] at h
  obtain ⟨v, hv⟩ := h
  exact ⟨v, by simpa only [smul_eq_C_mul, linForm] using hv.symm⟩

/-- Any polynomial of total degree one has a nonconstant linear part,
including in positive characteristic. -/
theorem affine_linear_of_degree_one {k : Type*} [Field k] {n : ℕ} (F : Poly k n)
    (hF : F.totalDegree = 1) : ∃ v : Vec k n, v ≠ 0 ∧ F = C (F.coeff 0) + linForm v := by
  classical
  obtain ⟨v, hv⟩ := homogeneous_one (homogeneousComponent_mem 1 F)
  have heq : F = C (F.coeff 0) + linForm v := by
    have h := sum_homogeneousComponent F
    rw [hF] at h
    simpa [Finset.sum_range_succ, homogeneousComponent_zero, hv] using h.symm
  refine ⟨v, ?_, heq⟩
  rintro rfl
  have hc : F = C (F.coeff 0) := by simpa [linForm] using heq
  have hdeg := congrArg MvPolynomial.totalDegree hc
  simp [hF] at hdeg

/-- An affine-linear phase of total degree one cancels for every nontrivial
additive character over every finite field. -/
theorem degree_one_phase_sum {k : Type*} [Field k] [Fintype k] {n : ℕ}
    (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (F : Poly k n) (hF : F.totalDegree = 1) :
    phaseSum ψ Set.univ (fun x ↦ eval x F) = 0 := by
  classical
  obtain ⟨v, hv, heq⟩ := affine_linear_of_degree_one F hF
  have hval (x : Vec k n) : eval x F = F.coeff 0 + dot v x := by
    calc eval x F = eval x (C (F.coeff 0) + linForm v) := congrArg (eval x) heq
      _ = _ := by simp [linForm, dot]
  simp only [phaseSum, Set.mem_univ, ite_true, hval, AddChar.map_add_eq_mul, ← Finset.mul_sum,
    sum_char_dot ψ hψ, hv, ite_false, mul_zero]

theorem pderiv_linForm {k : Type*} [Field k] {n : ℕ} (v : Vec k n) (i : Fin n) :
    pderiv i (linForm v) = C (v i) := by
  classical
  simp [linForm, pderiv_X, Pi.single_apply]

/-- The gradient of a homogeneous quadric is a symmetric linear map. Euler's
identity represents the quadric by one half of this matrix. -/
theorem quadric_gradient {k : Type*} [Field k] {n : ℕ} {Q : Poly k n}
    (hQ : Q.IsHomogeneous 2) :
    ∃ A : Mat k n, A.IsSymm ∧ (∀ i, pderiv i Q = linForm (A i)) ∧
      ∀ x, quad A x = 2*eval x Q := by
  choose row hrow using (fun i : Fin n ↦ homogeneous_one (F := pderiv i Q) hQ.pderiv)
  let A := Matrix.of row
  refine ⟨A, ?_, hrow, ?_⟩
  · apply Matrix.ext
    intro i j
    have h := pderiv_comm i j Q
    rw [hrow j, hrow i, pderiv_linForm, pderiv_linForm] at h
    exact MvPolynomial.C_injective (Fin n) k h
  · intro x
    have h := congrArg (eval x) hQ.sum_X_mul_pderiv
    simpa [quad, dot, Matrix.mulVec, dotProduct, A, hrow, linForm, two_nsmul, two_mul] using h

/-- A quadratic polynomial with smooth projective leading form has exact
Gauss norm q^(n/2) in odd characteristic. -/
theorem degree_two_phase_norm {k : Type*} [Field k] [Fintype k] {n : ℕ}
    (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (F : Poly k n) (hF : F.totalDegree = 2)
    (hchar : ringChar k ≠ 2) (hsmooth : singularCone (atInfinity F) ⊆ {0}) :
    ‖phaseSum ψ Set.univ (fun x ↦ eval x F)‖ = residueSize k ^ ((n:ℝ)/2) := by
  classical
  let Q := homogeneousComponent 2 F
  obtain ⟨A, hA, hgrad, hval⟩ := quadric_gradient (Q := Q) (homogeneousComponent_mem 2 F)
  obtain ⟨v, hv⟩ := homogeneous_one (homogeneousComponent_mem 1 F)
  have h2 := Ring.two_ne_zero hchar
  let M := (2:k)⁻¹ • A
  have hquad (x : Vec k n) : quad M x = eval x Q := by
    change dotProduct x (((2:k)⁻¹ • A).mulVec x) = _
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    change (2:k)⁻¹ * quad A x = _
    rw [hval, inv_mul_cancel_left₀ h2]
  have hinj (w : Vec k n) (hw : M.mulVec w = 0) : w = 0 := by
    have hAw : A.mulVec w = 0 := by simpa [M, Matrix.smul_mulVec, h2] using hw
    have hQw : eval w Q = 0 := by
      apply (mul_eq_zero.mp _).resolve_left h2
      rw [← hval]
      simp [quad, dot, hAw]
    have hgradw (i : Fin n) : eval w (pderiv i Q) = 0 := by
      simpa [hgrad, linForm, Matrix.mulVec, dotProduct] using congrFun hAw i
    let ι := algebraMap k (Alg k)
    have map_eval (P : Poly k n) : eval (ι ∘ w) (geometric P) = ι (eval w P) := by
      rw [geometric, eval_map, eval₂_comp]
    have hinf : atInfinity F = geometric Q := by simp [atInfinity, Q, hF]
    have hz : ι ∘ w = 0 := hsmooth <| by
      rw [hinf]
      exact ⟨by rw [map_eval, hQw, map_zero], fun i ↦ by
        change eval (ι ∘ w) (pderiv i (map ι Q)) = 0
        rw [pderiv_map, ← show geometric (pderiv i Q) = map ι _ from rfl, map_eval, hgradw, map_zero]⟩
    exact funext fun i ↦ ι.injective (by simpa using congrFun hz i)
  have hker : LinearMap.ker M.mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot'.mpr hinj
  have hr : M.rank = n := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker)]
    simp
  have hsum := (quadratic_rank_radical ψ hψ hchar M (hA.smul _) v).1
    (fun w hw ↦ by simp [hinj w hw, dot])
  have heq : F = C (F.coeff 0) + linForm v + Q := by
    have h := sum_homogeneousComponent F
    rw [hF] at h
    simpa [Q, Finset.sum_range_succ, homogeneousComponent_zero, hv] using h.symm
  have hphase (x : Vec k n) : eval x F = F.coeff 0 + (quad M x + dot v x) := by
    calc eval x F = eval x (C (F.coeff 0) + linForm v + Q) := congrArg (eval x) heq
      _ = _ := by simp [linForm, dot, hquad, add_comm, add_left_comm, add_assoc]
  have htwist : phaseSum ψ Set.univ (fun x ↦ eval x F) =
      ψ (F.coeff 0) * phaseSum ψ Set.univ (fun x ↦ quad M x + dot v x) := by
    simp [phaseSum, hphase, AddChar.map_add_eq_mul, Finset.mul_sum]
  rw [htwist, norm_mul, AddChar.norm_apply, one_mul, hsum, hr]
  congr 1
  ring

end DimensionGrowth
