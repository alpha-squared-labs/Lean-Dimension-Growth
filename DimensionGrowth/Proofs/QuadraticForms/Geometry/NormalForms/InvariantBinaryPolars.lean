/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionSecondPlane
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantBinaryConics

/-! The binary equation on an actual fibre and the quadratic polynomial
that detects its zero critical level in the original variables. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- Integrating the factorized first polar along an affine line gives
the entire quadratic fibre polynomial, including its diagonal term. -/
theorem invariantPolar_lineDifference (F : Poly k n) (u a b x : Vec k n)
    (factor : polar F u = linForm a * linForm b) (au : a ⬝ᵥ u = 0) :
    2*(eval (x+u) F-eval x F) = (a ⬝ᵥ x)*(2*(b ⬝ᵥ x)+b ⬝ᵥ u) := by
  obtain ⟨f,value,slope⟩ := affineLine_polar_evaluation F x u
  let m := (a ⬝ᵥ x)*(b ⬝ᵥ x)
  let c := (a ⬝ᵥ x)*(b ⬝ᵥ u)
  have form (v z : Vec k n) : eval z (linForm v) = v ⬝ᵥ z := by simp [linForm,dotProduct]
  have df : f.derivative = Polynomial.C m + Polynomial.C c * Polynomial.X := Polynomial.funext fun t ↦
    (slope t).trans (by simp [factor,form,dotProduct_add,dotProduct_smul,au,m,c]; ring)
  let g := Polynomial.C (2:k)*f -
    (Polynomial.C (2*m)*Polynomial.X + Polynomial.C c*Polynomial.X^2)
  have dz : g.derivative = 0 := by
    simp [g,df,Polynomial.derivative_pow]; ring
  have constant := Polynomial.eq_C_of_derivative_eq_zero dz
  have eq : g.eval 1 = g.eval 0 := by rw [constant,Polynomial.eval_C,Polynomial.eval_C]
  simp [g,value,m,c] at eq
  linear_combination eq

/-- The two restrictions of the linear residual polars agree on
opposite arguments. Translation in the two directions commutes in
the original ambient space. -/
theorem invariantPolar_symmetric (F : Poly k n) (D : Submodule k (Vec k n)) (a : Vec k n)
    (L : D →ₗ[k] Vec k n) (na : a ≠ 0) (sub : ∀ u : D, a ⬝ᵥ (u:Vec k n) = 0)
    (factor : ∀ u : D, polar F u = linForm a*linForm (L u)) (u v : D) :
    L u ⬝ᵥ (v:Vec k n) = L v ⬝ᵥ (u:Vec k n) := by
  classical
  obtain ⟨i,ni⟩ := Function.ne_iff.mp na
  change a i ≠ 0 at ni
  let x : Vec k n := Pi.single i 1
  have nx : a ⬝ᵥ x ≠ 0 := by simpa [x] using ni
  have ux := invariantPolar_lineDifference F u a (L u) x (factor u) (sub u)
  have vx := invariantPolar_lineDifference F v a (L v) x (factor v) (sub v)
  have uv := invariantPolar_lineDifference F v a (L v) (x+u) (factor v) (sub v)
  have vu := invariantPolar_lineDifference F u a (L u) (x+v) (factor u) (sub u)
  rw [add_right_comm x (v:Vec k n) u] at vu
  simp only [dotProduct_add,sub,add_zero] at uv vu
  apply mul_left_cancel₀ nx
  linear_combination (uv + ux - vu - vx)/2

def invariantBinaryCoefficients {D : Submodule k (Vec k n)} (L : D →ₗ[k] Vec k n)
    (u v : D) (x : Vec k n) : Vec k 6 :=
  ![L u ⬝ᵥ (u:Vec k n),2*(L u ⬝ᵥ (v:Vec k n)),L v ⬝ᵥ (v:Vec k n),2*(L u ⬝ᵥ x),2*(L v ⬝ᵥ x),0]

/-- The matrix of the quadratic part depends only on the two plane
directions. The two linear coefficients are first polars at the
chosen actual point of the fibre. -/
theorem invariantBinary_fibreEquation (F : Poly k n) (D : Submodule k (Vec k n)) (a : Vec k n)
    (L : D →ₗ[k] Vec k n) (na : a ≠ 0) (sub : ∀ u : D, a ⬝ᵥ (u:Vec k n) = 0)
    (factor : ∀ u : D, polar F u = linForm a*linForm (L u))
    (u v : D) (x : Vec k n) (s t : k) :
    2*(eval (x+(s • (u:Vec k n)+t • (v:Vec k n))) F-eval x F) =
      (a ⬝ᵥ x)*affineBinaryValue (invariantBinaryCoefficients L u v x) s t := by
  let d : D := s • u+t • v
  have eq := invariantPolar_lineDifference F d a (L d) x (factor d) (sub d)
  have sym := invariantPolar_symmetric F D a L na sub factor v u
  calc
    _ = (a ⬝ᵥ x)*(2*(L d ⬝ᵥ x)+L d ⬝ᵥ (d:Vec k n)) := eq
    _ = _ := by
      congr 1
      simp [d,invariantBinaryCoefficients,affineBinaryValue,smul_dotProduct,add_dotProduct,dotProduct_smul,dotProduct_add,sym]
      ring

def invariantBinaryLevelQuadric {D : Submodule k (Vec k n)} (L : D →ₗ[k] Vec k n) (u v : D) : Poly k n :=
  C (L u ⬝ᵥ (u:Vec k n))*linForm (L v)^2 -
  C (2*(L u ⬝ᵥ (v:Vec k n)))*linForm (L u)*linForm (L v) + C (L v ⬝ᵥ (v:Vec k n))*linForm (L u)^2

omit [CharZero k] in
theorem invariantBinaryLevelQuadric_homogeneous {D : Submodule k (Vec k n)} (L : D →ₗ[k] Vec k n) (u v : D) :
    (invariantBinaryLevelQuadric L u v).IsHomogeneous 2 := by
  have one (z : Vec k n) : (linForm z).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ 1 fun i _ ↦ (isHomogeneous_X k i).C_mul _
  have first := ((one (L v)).pow 2).C_mul (L u ⬝ᵥ (u:Vec k n))
  have second := (((one (L u)).C_mul (2*(L u ⬝ᵥ (v:Vec k n)))).mul (one (L v)))
  exact (first.sub second).add (((one (L u)).pow 2).C_mul _)

omit [CharZero k] in
theorem invariantBinaryLevelQuadric_value {D : Submodule k (Vec k n)} (L : D →ₗ[k] Vec k n)
    (u v : D) (x : Vec k n) : binaryCriticalLevel (invariantBinaryCoefficients L u v x) =
      4*eval x (invariantBinaryLevelQuadric L u v) := by
  have form (z : Vec k n) : eval x (linForm z) = z ⬝ᵥ x := by simp [linForm,dotProduct]
  simp [invariantBinaryCoefficients,invariantBinaryLevelQuadric,binaryCriticalLevel,form]; ring

/-- On the cubic, the zero norm level is cut out by a quadratic in the
original coordinates. For a nondegenerate binary block this quadratic
is nonzero, as is seen already by restricting it to the plane D. -/
theorem invariantBinaryLevelQuadric_regular {D : Submodule k (Vec k n)} (L : D →ₗ[k] Vec k n)
    (u v : D) (sym : L v ⬝ᵥ (u:Vec k n) = L u ⬝ᵥ (v:Vec k n))
    (nondeg : (L u ⬝ᵥ (u:Vec k n))*(L v ⬝ᵥ (v:Vec k n))-(L u ⬝ᵥ (v:Vec k n))^2 ≠ 0) :
    invariantBinaryLevelQuadric L u v ≠ 0 ∧ ∀ x : Vec k n,
      affineBinaryDiscriminant (invariantBinaryCoefficients L u v x) ≠ 0 ∧
        binaryCriticalLevel (invariantBinaryCoefficients L u v x) = 4*eval x (invariantBinaryLevelQuadric L u v) := by
  let A := L u ⬝ᵥ (u:Vec k n)
  let b := L u ⬝ᵥ (v:Vec k n)
  let c := L v ⬝ᵥ (v:Vec k n)
  let δ := A*c-b^2
  have nz : δ ≠ 0 := nondeg
  have form (w x : Vec k n) : eval x (linForm w) = w ⬝ᵥ x := by simp [linForm,dotProduct]
  let Q := invariantBinaryLevelQuadric L u v
  have value (x : Vec k n) : eval x Q =
      A*(L v ⬝ᵥ x)^2-2*b*(L u ⬝ᵥ x)*(L v ⬝ᵥ x)+c*(L u ⬝ᵥ x)^2 := by
    simp [Q,invariantBinaryLevelQuadric,A,b,c,form]
  constructor
  · intro zero
    have van (x : Vec k n) : eval x Q = 0 := by simp [Q,zero]
    have first : A*δ = 0 := (show eval (u:Vec k n) Q = A*δ by rw [value,sym]; dsimp [A,b,c,δ]; ring).symm.trans (van u)
    have last : c*δ = 0 := (show eval (v:Vec k n) Q = c*δ by rw [value]; dsimp [A,b,c,δ]; ring).symm.trans (van v)
    have both : (A+2*b+c)*δ = 0 := (show eval ((u:Vec k n)+(v:Vec k n)) Q = (A+2*b+c)*δ by
      rw [value,dotProduct_add,dotProduct_add,sym]; dsimp [A,b,c,δ]; ring).symm.trans (van _)
    have ha := (mul_eq_zero.mp first).resolve_right nz
    have hc := (mul_eq_zero.mp last).resolve_right nz
    have hb : b = 0 := by linear_combination ((mul_eq_zero.mp both).resolve_right nz-ha-hc)/2
    exact nz (by simp [δ,ha,hb])
  · intro x
    have disc : affineBinaryDiscriminant (invariantBinaryCoefficients L u v x) = -4*δ := by
      simp [invariantBinaryCoefficients,affineBinaryDiscriminant,δ,A,b,c]; ring
    refine ⟨disc ▸ mul_ne_zero (by norm_num) nz,?_⟩
    exact invariantBinaryLevelQuadric_value L u v x

end DimensionGrowth
