/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneCurveTaylorCoefficients
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneCurveSeriesDegrees
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! Removing the constant and two linear Taylor coefficients gives an
integral implicit equation with derivative one. Scaling the independent
increment by the square of the original partial derivative clears the
denominators simultaneously in every characteristic. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical Polynomial PowerSeries
namespace DimensionGrowth.PlaneSeries

variable {k : Type*} [Field k]

def highTerms (F : Poly k 2) : Finset (Fin 2 →₀ ℕ) :=
  (planeTaylorPolynomial F).support.filter fun e ↦ 2≤e 0+e 1

def weightedCoeff (F : Poly k 2) (e : Fin 2 →₀ ℕ) : Poly k 2 :=
  (planeTaylorPolynomial F).coeff e * (pderiv 1 F)^(2*e 0+e 1-2)

theorem weightedCoeff_degree (F : Poly k 2) {e : Fin 2 →₀ ℕ} (he : e∈highTerms F) :
    (weightedCoeff F e).totalDegree ≤ F.totalDegree*(2*e 0+e 1-1) := by
  let d := F.totalDegree
  have high := (Finset.mem_filter.mp he).2
  have diff : (pderiv 1 F).totalDegree ≤ d := (totalDegree_pderiv_le ..).trans (Nat.sub_le ..)
  apply (totalDegree_mul ..).trans
  have l := planeTaylorPolynomial_coeffDegree F e
  have r := (totalDegree_pow (pderiv 1 F) (2*e 0+e 1-2)).trans (Nat.mul_le_mul_left _ diff)
  change _ ≤ d*_
  apply (Nat.add_le_add l r).trans_eq
  change d+_ = _
  rw [Nat.mul_comm (2*e 0+e 1-2) d, Nat.add_comm d,←Nat.mul_succ]
  congr 1
  omega

theorem taylor_separate (F : Poly k 2) {B : Type*} [CommRing B] [Algebra k B]
    (φ : Poly k 2 →ₐ[k] B) (u v : B) :
    aeval ![φ (X 0)+u,φ (X 1)+v] F =
      φ F+φ (pderiv 0 F)*u+φ (pderiv 1 F)*v+
        ∑ e ∈ highTerms F, φ ((planeTaylorPolynomial F).coeff e)*u^(e 0)*v^(e 1) := by
  let e₀ := Finsupp.single (0 : Fin 2) 1
  let e₁ := Finsupp.single (1 : Fin 2) 1
  let term (e : Fin 2 →₀ ℕ) := φ ((planeTaylorPolynomial F).coeff e)*u^(e 0)*v^(e 1)
  let S := insert 0 (insert e₀ (insert e₁ (highTerms F)))
  have covers : (planeTaylorPolynomial F).support ⊆ S := by
    intro e he
    by_cases high : 2≤e 0+e 1
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨he,high⟩)))
    have ext (e f : Fin 2 →₀ ℕ) (h0 : e 0=f 0) (h1 : e 1=f 1) : e=f :=
      Finsupp.ext fun i ↦ by fin_cases i <;> assumption
    by_cases x : e 0=0
    · by_cases y : e 1=0
      · exact Finset.mem_insert.mpr (Or.inl (ext _ _ x y))
      · have eq : e=e₁ := ext _ _ (by simpa [e₁] using x) (by simp [e₁]; omega)
        simp [S,eq]
    · have eq : e=e₀ := ext _ _ (by simp [e₀]; omega) (by simp [e₀]; omega)
      simp [S,eq]
  have ex := planeTaylorPolynomial_eval F φ ![u,v]
  have coords : (fun i : Fin 2 ↦ φ (X i)+(![u,v] i)) = ![φ (X 0)+u,φ (X 1)+v] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [coords] at ex
  change _ = ∑ e ∈ (planeTaylorPolynomial F).support, term e at ex
  have extend := Finset.sum_subset (f:=term) covers (fun e _ h ↦ by simp [term,notMem_support_iff.mp h])
  rw [ex,extend]
  have hz : (0 : Fin 2 →₀ ℕ) ∉ insert e₀ (insert e₁ (highTerms F)) := by
    simp [e₀,e₁,highTerms,eq_comm]
  have hx : e₀ ∉ insert e₁ (highTerms F) := by
    have ne : e₀≠e₁ := fun eq ↦ by simpa [e₀,e₁] using congrArg (fun e : Fin 2 →₀ ℕ ↦ e 0) eq
    simp [e₀,highTerms,ne]
  have hy : e₁ ∉ highTerms F := by simp [e₁,highTerms]
  simp only [S,Finset.sum_insert hz,Finset.sum_insert hx,Finset.sum_insert hy]
  simp [term,e₀,e₁,planeTaylorPolynomial_constant,planeTaylorPolynomial_linear,add_assoc]

/-- The scaled implicit equation in the unknown series `V`, where
`x'=x+D²t` and `y'=y+DtV` with `D=F_y`. -/
def implicitPolynomial (F : Poly k 2) : (Poly k 2)⟦X⟧[X] :=
  Polynomial.X + Polynomial.C (PowerSeries.C (pderiv 0 F)) +
    ∑ e ∈ highTerms F, Polynomial.C (PowerSeries.X^(e 0+e 1-1)*PowerSeries.C (weightedCoeff F e)) *
      Polynomial.X^(e 1)

theorem implicitPolynomial_reduction (F : Poly k 2) :
    (implicitPolynomial F).map PowerSeries.constantCoeff = Polynomial.X+Polynomial.C (pderiv 0 F) := by
  simp only [implicitPolynomial,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,PowerSeries.constantCoeff_C,
    Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,map_mul,map_pow,PowerSeries.constantCoeff_X]
  rw [Finset.sum_eq_zero,add_zero]
  intro e he
  have high := (Finset.mem_filter.mp he).2
  have pos : e 0+e 1-1≠0 := by omega
  simp [zero_pow pos]

theorem implicitPolynomial_eval (F : Poly k 2) (z : (Poly k 2)⟦X⟧) :
    (implicitPolynomial F).eval z = z + PowerSeries.C (pderiv 0 F) +
      ∑ e ∈ highTerms F, PowerSeries.X^(e 0+e 1-1)*(PowerSeries.C (weightedCoeff F e)*z^(e 1)) := by
  simp [implicitPolynomial,Polynomial.eval_finsetSum,mul_assoc]

end DimensionGrowth.PlaneSeries
