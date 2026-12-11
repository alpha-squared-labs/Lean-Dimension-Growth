/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.BinaryCubicHessianPhase

/-! A nonzero binary Hessian twist occurring in the remaining WEIL1
estimate is itself a point of the smooth cubic parameter open. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.WeilDeformation
variable {k : Type} [Field k]

private theorem firstCoordinateZero (a b c d x y : k) (disc : binaryCubicDelta a b c d ≠ 0)
    (P : a*x^2 + 2*b*x*y + c*y^2 = 0) (Q : b*x^2 + 2*c*x*y + d*y^2 = 0) : x = 0 := by
  have z : binaryCubicDelta a b c d * x^3 = 0 := by
    unfold binaryCubicDelta
    linear_combination ((a*d^2-5*b*c*d+4*c^3)*x + (2*c^2*d-2*b*d^2)*y)*P +
      ((4*b^2*d-3*b*c^2-a*c*d)*x + (2*b*c*d-2*c^3)*y)*Q
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp z).resolve_left disc)

private def cubic (a b c d : k) : Poly k 2 :=
  C a*X 0^3 + C (3*b)*(X 0^2*X 1) + C (3*c)*(X 0*X 1^2) + C d*X 1^3

private theorem cubicHomogeneous (a b c d : k) : (cubic a b c d).IsHomogeneous 3 :=
  (((isHomogeneous_C_mul_X_pow a 0 3).add (((isHomogeneous_X_pow 0 2).mul
    (isHomogeneous_X k 1)).C_mul (3*b))).add (((isHomogeneous_X k 0).mul
    (isHomogeneous_X_pow 1 2)).C_mul (3*c))).add (isHomogeneous_C_mul_X_pow d 1 3)

private theorem cubicSmooth (a b c d : k) (disc : binaryCubicDelta a b c d ≠ 0) (three : (3:k) ≠ 0) :
    singularCone (cubic a b c d) ⊆ {0} := by
  intro z hz
  let x := z 0
  let y := z 1
  have first : a*x^2 + 2*b*x*y + c*y^2 = 0 := by
    apply (mul_eq_zero.mp (show 3*(a*x^2+2*b*x*y+c*y^2) = 0 from ?_)).resolve_left three
    have eq := hz.2 0
    simp [cubic,pderiv_X] at eq
    dsimp [x,y]
    linear_combination eq
  have second : b*x^2 + 2*c*x*y + d*y^2 = 0 := by
    apply (mul_eq_zero.mp (show 3*(b*x^2+2*c*x*y+d*y^2) = 0 from ?_)).resolve_left three
    have eq := hz.2 1
    simp [cubic,pderiv_X] at eq
    dsimp [x,y]
    linear_combination eq
  have rev : binaryCubicDelta d c b a ≠ 0 := by
    convert disc using 1
    unfold binaryCubicDelta
    ring
  apply _root_.funext
  intro j
  fin_cases j
  · exact firstCoordinateZero a b c d x y disc first second
  · exact firstCoordinateZero d c b a y x rev (by linear_combination second) (by linear_combination first)

private def quadratic (a b c d u : k) : Poly k 2 :=
  C (u*(a*c-b^2))*X 0^2 + C (u*(a*d-b*c))*(X 0*X 1) + C (u*(b*d-c^2))*X 1^2
private def lower (a b c d u l m w : k) : Poly k 2 :=
  quadratic a b c d u + (C l*X 0 + C m*X 1) + C w

@[no_expose] def hessianTwistPolynomial (a b c d u l m w : k) : Poly k 2 :=
  cubic a b c d + lower a b c d u l m w

theorem eval_hessianTwistPolynomial (a b c d u l m w : k) (z : Vec k 2) :
    eval z (hessianTwistPolynomial a b c d u l m w) =
      binaryCubicAffinePhase a b c d l m w z + u*binaryCubicHessianQuadratic a b c d z := by
  simp [hessianTwistPolynomial,cubic,lower,quadratic,binaryCubicAffinePhase,binaryCubicHessianQuadratic]
  ring

/-- The binary discriminant test supplies the precise geometric leading-form
hypothesis after extension to the algebraic closure. -/
theorem hessianTwistPolynomial_parameter (a b c d u l m w : k)
    (disc : binaryCubicDelta a b c d ≠ 0) (three : (3:k) ≠ 0) :
    let F := hessianTwistPolynomial a b c d u l m w
    F.totalDegree = 3 ∧ singularCone (atInfinity F) ⊆ {0} := by
  let H := cubic a b c d
  let Q := quadratic a b c d u
  have hH := cubicHomogeneous a b c d
  have nz : H ≠ 0 := by
    intro h
    let z : Vec k 2 := ![1,0]
    have hz : z ∈ singularCone H := by rw [h]; simp [singularCone]
    have eq : z = 0 := cubicSmooth a b c d disc three hz
    have h₀ := congrFun eq 0
    simp [z] at h₀
  have degH : H.totalDegree = 3 := hH.totalDegree nz
  have hQ : Q.IsHomogeneous 2 := ((isHomogeneous_C_mul_X_pow _ 0 2).add
    (((isHomogeneous_X k 0).mul (isHomogeneous_X k 1)).C_mul _)).add (isHomogeneous_C_mul_X_pow _ 1 2)
  have linear := ((isHomogeneous_C_mul_X l (0:Fin 2)).add (isHomogeneous_C_mul_X m 1)).totalDegree_le
  have hlow : (lower a b c d u l m w).totalDegree < 3 := by
    unfold lower
    apply lt_of_le_of_lt (totalDegree_add ..)
    apply max_lt (lt_of_le_of_lt (totalDegree_add ..) (max_lt (Nat.lt_succ_of_le hQ.totalDegree_le) (by omega))) (by simp)
  have degree : (hessianTwistPolynomial a b c d u l m w).totalDegree = 3 :=
    (totalDegree_add_eq_left_of_totalDegree_lt (show (lower a b c d u l m w).totalDegree < H.totalDegree by omega)).trans degH
  refine ⟨degree,?_⟩
  rw [atInfinity,degree,hessianTwistPolynomial,map_add,homogeneousComponent_eq_zero 3 _ hlow,add_zero,homogeneousComponent_eq_self hH]
  let ι := algebraMap k (Alg k)
  have mapC : geometric (cubic a b c d) = cubic (ι a) (ι b) (ι c) (ι d) := by simp [geometric,cubic,ι,map_ofNat]
  rw [mapC]
  apply cubicSmooth
  · simpa only [binaryCubicDelta,map_sub,map_pow,map_mul,map_ofNat,map_zero] using (ι.injective.ne disc : ι (binaryCubicDelta a b c d) ≠ ι 0)
  · simpa only [map_ofNat,map_zero] using (ι.injective.ne three : ι 3 ≠ ι 0)

end DimensionGrowth.WeilDeformation
