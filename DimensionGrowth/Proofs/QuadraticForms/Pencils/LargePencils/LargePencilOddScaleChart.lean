/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOriginalScalars
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import Mathlib.Tactic

/-! Finite geometric levels and arithmetic traces on the scale torus. -/
public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.RegularPencil
set_option autoImplicit false
set_option quotPrecheck false
variable {k : Type} [Field k]

private def torus (K : Type) [Field K] : Set (Vec K 2) := {x | x 0*x 1=1}
private def scalePolynomial (c a d : k) (j : ℕ) : Poly k 2 :=
  C c*X 0^(3*j)+C a*X 0^j+C d*X 1^j

private theorem torusGeometry (K : Type) [Field K] [Infinite K] :
    complexity (torus K) 5 ∧ dimAtMost (torus K) 1 := by
  let P : Poly K 2 := X 0*X 1-1
  have eq : {x | eval x P=0}=torus K := by ext x; simp [torus,P,sub_eq_zero]
  have deg : P.totalDegree ≤ 2 := (totalDegree_sub ..).trans (max_le
    ((totalDegree_mul ..).trans (by simp)) (by simp))
  let Z : Chart K 2 := ⟨[P],[]⟩
  have bounded : Z.bounded 2 := by simpa [Z,Chart.bounded] using deg
  have read : Z.carrier=torus K := by simpa [Z,Chart.carrier] using eq
  have nz : P≠0 := fun zero ↦ by
    have ev := congrArg (eval (0 : Vec K 2)) zero
    simp [P] at ev
  exact ⟨read ▸ Chart.complexity_carrier bounded,eq ▸ hypersurface_dimAtMost (d:=1) nz⟩

private theorem levelPolynomial_ne {K : Type} [Field K] (c a d s : K) (j : ℕ) (small : j=1 ∨ j=2)
    (live : c≠0 ∨ a≠0 ∨ d≠0) :
    (Polynomial.C c*Polynomial.X^(4*j)+Polynomial.C a*Polynomial.X^(2*j)-
      Polynomial.C s*Polynomial.X^j+Polynomial.C d : Polynomial K)≠0 := by
  intro eq
  rcases small with rfl | rfl <;> simp only [Nat.reduceMul] at eq
  all_goals
    first
    | have c0 := congrArg (fun f : Polynomial K ↦ f.coeff 4) eq
      have a0 := congrArg (fun f : Polynomial K ↦ f.coeff 2) eq
      have d0 := congrArg (fun f : Polynomial K ↦ f.coeff 0) eq
      simp [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_C] at c0 a0 d0
      exact live.elim (· c0) (fun h ↦ h.elim (· a0) (· d0))
    | have c0 := congrArg (fun f : Polynomial K ↦ f.coeff 8) eq
      have a0 := congrArg (fun f : Polynomial K ↦ f.coeff 4) eq
      have d0 := congrArg (fun f : Polynomial K ↦ f.coeff 0) eq
      simp [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_C] at c0 a0 d0
      exact live.elim (· c0) (fun h ↦ h.elim (· a0) (· d0))

private theorem scaleFibres (c a d : k) (j : ℕ) (small : j=1 ∨ j=2)
    (live : c≠0 ∨ a≠0 ∨ d≠0) (s : Alg k) :
    {x | x∈torus (Alg k) ∧ eval x (geometric (scalePolynomial c a d j))=s}.Finite := by
  let φ := algebraMap k (Alg k)
  let f := Polynomial.C (φ c)*Polynomial.X^(4*j)+Polynomial.C (φ a)*Polynomial.X^(2*j)-
    Polynomial.C s*Polynomial.X^j+Polynomial.C (φ d)
  have nz : f≠0 := levelPolynomial_ne (φ c) (φ a) (φ d) s j small (by simpa [φ] using live)
  apply (f.roots.toFinset.finite_toSet.image (fun x ↦ (![x,x⁻¹] : Vec (Alg k) 2))).subset
  intro x hx
  obtain ⟨unit,val⟩ := hx
  change x 0*x 1=1 at unit
  have first : x 0≠0 := fun zero ↦ by simp [zero] at unit
  have inv : x 1=(x 0)⁻¹ := eq_inv_of_mul_eq_one_right unit
  refine ⟨x 0,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr ?_),?_⟩
  · simp only [geometric,scalePolynomial,map_add,map_mul,map_C,map_X,map_pow,eval_C,eval_X,inv] at val
    change f.eval (x 0)=0
    change φ c*(x 0)^(3*j)+φ a*(x 0)^j+φ d*((x 0)⁻¹)^j=s at val
    simp only [f,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X]
    rcases small with rfl | rfl <;> simp only [Nat.reduceMul] at val ⊢ <;>
      field_simp [first] at val <;> linear_combination val
  · funext i
    fin_cases i <;> simp [inv]

private theorem scaleTrace [Fintype k] (ψ : AddChar k ℂ) (c a d : k) (j : ℕ) :
    extensionSum (polynomialPhase (torus (Alg k)) (scalePolynomial c a d j)) (Algebra.ofId k (Alg k)) ψ 0 =
      ∑ x : k, if x=0 then 0 else ψ (c*x^(3*j)+a*x^j+d/x^j) := by
  rw [polynomialPhase_ground_sum,←(finTwoArrowEquiv k).symm.sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  change (∑ y : k, if geomGrid (torus (Alg k)) ![x,y] then ψ (eval ![x,y] (scalePolynomial c a d j)) else 0)=_
  have mask (y : k) : geomGrid (torus (Alg k)) ![x,y] ↔ x*y=1 := by
    change algebraMap k (Alg k) x * algebraMap k (Alg k) y=1 ↔ _
    rw [←map_mul,←map_one (algebraMap k (Alg k))]
    exact (algebraMap k (Alg k)).injective.eq_iff
  simp_rw [mask]
  by_cases z : x=0
  · simp [z]
  · have cond (y : k) : x*y=1 ↔ y=x⁻¹ := ⟨eq_inv_of_mul_eq_one_right,fun h ↦ h ▸ mul_inv_cancel₀ z⟩
    simp_rw [cond]
    simp [z,scalePolynomial,div_eq_mul_inv]

end DimensionGrowth.RegularPencil
