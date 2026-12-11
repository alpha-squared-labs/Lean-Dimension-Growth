/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The determinant of the binary cubic Hessian is a quadratic form.
Its own Hessian determinant is nonzero for a geometrically squarefree
cubic, including cubics with a simple root at infinity. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]

omit [CharZero k] in
/-- The contraction of all three slots of the cubic tensor. -/
theorem cubicHessian_euler {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (x : Vec k n) :
    x ⬝ᵥ hessian F x *ᵥ x = 6 * eval x F := by
  rw [cubicHessian_mul_self hom,dotProduct_smul,smul_eq_mul]
  have e := congrArg (eval x) hom.sum_X_mul_pderiv
  simp only [map_sum,map_mul,eval_X,nsmul_eq_mul,map_natCast] at e
  change 2 * (∑ j, x j * eval x (pderiv j F)) = _
  linear_combination 2 * e

omit [CharZero k] in
private theorem binaryTensor_entries {G : Poly k 2} (hom : G.IsHomogeneous 3) :
    ∃ a b c d : k, (∀ x, hessian G x =
      !![a*x 0+b*x 1, b*x 0+c*x 1; b*x 0+c*x 1, c*x 0+d*x 1]) ∧
      ∀ x, 6 * eval x G = a*x 0^3 + 3*b*x 0^2*x 1 + 3*c*x 0*x 1^2 + d*x 1^3 := by
  let e (i : Fin 2) : Vec k 2 := Pi.single i 1
  let M := hessian G (e 0)
  let N := hessian G (e 1)
  have ms : M 1 0 = M 0 1 := (hessian_isSymm G (e 0)).apply 0 1
  have ns : N 1 0 = N 0 1 := (hessian_isSymm G (e 1)).apply 0 1
  have inter : M.col 1 = N.col 0 := by
    simpa only [M,N,e,mulVec_single_one] using cubicHessian_mul_swap hom (e 0) (e 1)
  have b : N 0 0 = M 0 1 := (congrFun inter 0).symm
  have c : M 1 1 = N 0 1 := (congrFun inter 1).trans ns
  have expanded (x : Vec k 2) : hessian G x =
      !![M 0 0*x 0+M 0 1*x 1, M 0 1*x 0+N 0 1*x 1;
         M 0 1*x 0+N 0 1*x 1, N 0 1*x 0+N 1 1*x 1] := by
    have coords : x = x 0 • e 0 + x 1 • e 1 := by
      funext i
      fin_cases i <;> simp [e]
    have add : hessian G x = x 0 • M + x 1 • N := by
      rw [← cubicHessianMap_apply hom,congrArg (cubicHessianMap G) coords,map_add,map_smul,map_smul,
        cubicHessianMap_apply hom,cubicHessianMap_apply hom]
    rw [add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ms,ns,b,c,mul_comm]
  refine ⟨M 0 0,M 0 1,N 0 1,N 1 1,expanded,fun x ↦ ?_⟩
  rw [← cubicHessian_euler hom,expanded]
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

/-- Classical repeated-factor criterion, in the binomial-coefficient
normalization. The formula also treats a vanishing first coefficient. -/
private theorem repeatedFactor (a b c d : k)
    (disc : (b*c-a*d)^2 - 4*(b^2-a*c)*(c^2-b*d) = 0) :
    ∃ l m u v : k, ∀ x y : k,
      a*x^3 + 3*b*x^2*y + 3*c*x*y^2 + d*y^3 = (l*x+m*y)^2*(u*x+v*y) := by
  by_cases na : a = 0
  · subst a
    by_cases nb : b = 0
    · subst b
      exact ⟨0,1,3*c,d,fun x y ↦ by ring⟩
    · have relation : 4*b*d = 3*c^2 := by
        apply (mul_left_cancel₀ (pow_ne_zero 2 nb))
        linear_combination disc
      refine ⟨1,c/(2*b),0,3*b,fun x y ↦ ?_⟩
      field_simp
      linear_combination b*y^3*relation
  let U := b^2-a*c
  let V := b*c-a*d
  by_cases zero : U = 0
  · have vzero : V = 0 := by
      change V^2 - 4*U*(c^2-b*d) = 0 at disc
      simpa [zero] using disc
    refine ⟨1,b/a,a,b,fun x y ↦ ?_⟩
    dsimp only [U,V] at zero vzero
    field_simp
    linear_combination -3*a*x*y^2*zero - b*y^3*zero - a*y^3*vzero
  · let r := -V/(2*U)
    have e1 : a*r^2+2*b*r+c = 0 := by
      dsimp only [r]
      field_simp
      dsimp only [U,V]
      linear_combination a*disc
    have e2 : d-(3*b+2*a*r)*r^2 = 0 := by
      dsimp only [r]
      field_simp
      dsimp only [U,V]
      linear_combination (a*(b*c-a*d)+b*(b^2-a*c))*disc
    refine ⟨1,-r,a,3*b+2*a*r,fun x y ↦ ?_⟩
    linear_combination 3*x*y^2*e1 + y^3*e2

/-- The binary cubic determines a symmetric, nonsingular quadratic form
whose diagonal is twice the determinant of its Hessian. -/
theorem squarefreeBinary_hessianDiscriminant {G : Poly k 2} (hom : G.IsHomogeneous 3)
    (squarefree : Squarefree (geometric G)) :
    ∃ Q : Mat k 2, Q.IsSymm ∧ Q.det ≠ 0 ∧
      ∀ x : Vec k 2, x ⬝ᵥ Q *ᵥ x = 2 * (hessian G x).det := by
  obtain ⟨a,b,c,d,entries,value⟩ := binaryTensor_entries hom
  let Q : Mat k 2 := !![2*(a*c-b^2),a*d-b*c;a*d-b*c,2*(b*d-c^2)]
  refine ⟨Q,Matrix.IsSymm.ext (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl),?_,?_⟩
  · intro zero
    have disc : (b*c-a*d)^2-4*(b^2-a*c)*(c^2-b*d) = 0 := by
      simp [Q,Matrix.det_fin_two] at zero
      linear_combination -zero
    obtain ⟨l,m,u,v,factor⟩ := repeatedFactor a b c d disc
    let L : Poly k 2 := C l*X 0+C m*X 1
    let T : Poly k 2 := C ((6:k)⁻¹)*(C u*X 0+C v*X 1)
    have eq : G = (L*L)*T := by
      apply MvPolynomial.funext
      intro x
      simp only [L,T,map_mul,map_add,eval_C,eval_X]
      have val := (value x).trans (factor (x 0) (x 1))
      linear_combination val / 6
    let φ : Poly k 2 →+* Poly (Alg k) 2 := MvPolynomial.map (algebraMap k (Alg k))
    have divides : φ L * φ L ∣ geometric G := ⟨φ T,by change φ G = _; rw [eq,map_mul,map_mul]⟩
    have unit : IsUnit (eval (0 : Vec (Alg k) 2) (φ L)) := (squarefree _ divides).map _
    have vanish : eval (0 : Vec (Alg k) 2) (φ L) = 0 := by simp [φ,L]
    exact unit.ne_zero vanish
  · intro x
    rw [entries]
    simp [Q,Matrix.det_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    ring

end DimensionGrowth
