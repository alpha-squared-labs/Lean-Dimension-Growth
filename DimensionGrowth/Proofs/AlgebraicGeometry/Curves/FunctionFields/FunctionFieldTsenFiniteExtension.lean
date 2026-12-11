/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.FunctionFields.FunctionFieldTsen
public import Mathlib.LinearAlgebra.Dimension.Free

/-! Tsen's C1 theorem after any finite extension, by restriction of
scalars in a field basis. No separability assumption enters. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.FunctionFieldTsen

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {σ β : Type*}

/-- Apply an individual ground-field linear coordinate to all coefficients. -/
def coordinateForm (l : E →ₗ[K] K) (P : MvPolynomial σ E) : MvPolynomial σ K :=
  ∑ u ∈ P.support, monomial u (l (P.coeff u))

private theorem coordinateForm_homogeneous (l : E →ₗ[K] K) {P : MvPolynomial σ E} {d : ℕ}
    (hom : P.IsHomogeneous d) : (coordinateForm l P).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro u hu
  apply isHomogeneous_monomial
  rw [Finsupp.degree_eq_weight_one]
  exact hom (mem_support_iff.mp hu)

theorem eval_coordinateForm (l : E →ₗ[K] K) (P : MvPolynomial σ E) (x : σ → K) :
    eval x (coordinateForm l P) = l (eval (algebraMap K E ∘ x) P) := by
  classical
  rw [coordinateForm,map_sum,eval_eq (algebraMap K E ∘ x),map_sum]
  apply Finset.sum_congr rfl
  intro u _
  let a := ∏ i ∈ u.support, x i ^ u i
  have ha : algebraMap K E a = ∏ i ∈ u.support, (algebraMap K E (x i)) ^ u i := by
    simp [a]
  rw [eval_monomial]
  change l (P.coeff u) * a = l (P.coeff u * ∏ i ∈ u.support, algebraMap K E (x i) ^ u i)
  rw [← ha,mul_comm (P.coeff u),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

variable [Fintype β] (b : Module.Basis β K E)

def basisCoordinate (i : σ) : MvPolynomial (σ × β) E :=
  ∑ a : β, C (b a) * X (i,a)

private theorem basisCoordinate_linear (i : σ) : (basisCoordinate b i).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun a _ ↦ (isHomogeneous_X E (i,a)).C_mul _)

private theorem eval_basisCoordinate (i : σ) (x : σ × β → K) :
    eval (algebraMap K E ∘ x) (basisCoordinate b i) = b.equivFun.symm (fun a ↦ x (i,a)) := by
  rw [Module.Basis.equivFun_symm_apply]
  simp only [basisCoordinate,map_sum,map_mul,eval_C,eval_X,Function.comp_apply,Algebra.smul_def]
  exact Finset.sum_congr rfl (fun a _ ↦ mul_comm ..)

theorem evaluate_restricted (F : MvPolynomial σ E) (x : σ × β → K) :
    eval (algebraMap K E ∘ x) (aeval (basisCoordinate b) F) =
      eval (fun i ↦ b.equivFun.symm (fun a ↦ x (i,a))) F := by
  have h : (eval (algebraMap K E ∘ x)).comp (aeval (basisCoordinate b)).toRingHom =
      eval (fun i ↦ b.equivFun.symm (fun a ↦ x (i,a))) := by
    apply ringHom_ext
    · intro r
      simp
    · intro i
      simpa using eval_basisCoordinate b i x
  exact RingHom.congr_fun h F

variable [Fintype σ]

/-- A finite extension of k(t) is C1, including an inseparable one.
A degree-d homogeneous equation in n unknowns restricts to [E:k(t)]
degree-d equations in n[E:k(t)] coordinates. -/
theorem finiteExtension_C1 (k : Type*) [Field k] [IsAlgClosed k] [Algebra (RatFunc k) E]
    [FiniteDimensional (RatFunc k) E] (F : MvPolynomial σ E) {d : ℕ} (hom : F.IsHomogeneous d) (positive : 0 < d)
    (width : d < Fintype.card σ) :
    ∃ x : σ → E, x ≠ 0 ∧ eval x F = 0 := by
  classical
  let b := Module.finBasis (RatFunc k) E
  let P := aeval (basisCoordinate b) F
  have hP : P.IsHomogeneous d := by
    simpa only [one_mul] using hom.aeval (basisCoordinate b) (basisCoordinate_linear b)
  let G (a : Fin (Module.finrank (RatFunc k) E)) := coordinateForm (b.coord a) P
  have hG (a) : (G a).IsHomogeneous d := coordinateForm_homogeneous _ hP
  have zG (a) : eval 0 (G a) = 0 := by
    rw [eval_zero]
    exact (hG a).coeff_eq_zero (by simpa using positive.ne)
  have size : Fintype.card (Fin (Module.finrank (RatFunc k) E)) * d <
      Fintype.card (σ × Fin (Module.finrank (RatFunc k) E)) := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    rw [Nat.mul_comm _ d]
    exact Nat.mul_lt_mul_of_pos_right width Module.finrank_pos
  obtain ⟨x,nx,sol⟩ := rational_system G d (fun a ↦ (hG a).totalDegree_le) zG size
  let y (i : σ) := b.equivFun.symm (fun a ↦ x (i,a))
  refine ⟨y,?_,?_⟩
  · intro eq
    apply nx
    funext u
    have ey : b.equivFun (y u.1) = 0 := by rw [congrFun eq u.1]; exact b.equivFun.map_zero
    exact (congrFun (b.equivFun.apply_symm_apply (fun a ↦ x (u.1,a))).symm u.2).trans (congrFun ey u.2)
  · apply b.equivFun.injective
    rw [b.equivFun.map_zero]
    funext a
    change b.coord a (eval y F) = 0
    exact ((congrArg (b.coord a) (evaluate_restricted b F x)).symm.trans
      (eval_coordinateForm (b.coord a) P x).symm).trans (sol a)

end DimensionGrowth.FunctionFieldTsen
