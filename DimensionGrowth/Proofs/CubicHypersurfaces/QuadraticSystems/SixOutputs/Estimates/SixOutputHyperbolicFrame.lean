/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.ConjugateModels.SixOutputConjugateWittTransfer
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputCubeResidualRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareCentre

/-! The hyperbolic binary block in the five-free-coordinate model is the
sixth mixed output after a rational permutation and a factor of two. -/
@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.SixOutputHyperbolic
open SixOutputMixedFrame SixOutputConjugate
variable {k : Type} [Field k]

def cubic (c : k) : Poly k 10 :=
  X 0*X 7*X 7+X 1*X 7*X 8+X 2*X 8*X 8+X 3*X 9*X 7+X 4*X 9*X 8+
    C 2*(X 7*X 5*X 6)+C c*(X 9*X 9*X 9)

theorem cubic_hom (c : k) : (cubic c).IsHomogeneous 3 := by
  have term (i j l : Fin 10) : (X i*X j*X l : Poly k 10).IsHomogeneous 3 :=
    ((isHomogeneous_X k i).mul (isHomogeneous_X k j)).mul (isHomogeneous_X k l)
  exact ((((((term 0 7 7).add (term 1 7 8)).add (term 2 8 8)).add (term 3 9 7)).add (term 4 9 8)).add
    ((term 7 5 6).C_mul 2)).add ((term 9 9 9).C_mul c)

def six [NeZero (2:k)] : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4) where
  toFun z := (![z 2,z 1,z 0,z 4,2*z 6,z 3],![z 8,z 7,z 5,z 9])
  invFun q := ![q.1 2,q.1 1,q.1 0,q.1 5,q.1 3,q.2 2,q.1 4/2,q.2 1,q.2 0,q.2 3]
  left_inv z := by funext i;fin_cases i <;> simp [NeZero.ne (2:k)]
  right_inv q := by
    apply Prod.ext
    · funext i;fin_cases i <;> simp
      field_simp [NeZero.ne (2:k)]
    · funext i;fin_cases i <;> rfl
  map_add' x y := by
    apply Prod.ext
    · funext i;fin_cases i <;> simp [mul_add]
    · funext i;fin_cases i <;> rfl
  map_smul' t x := by
    apply Prod.ext
    · funext i;fin_cases i <;> simp [mul_left_comm]
    · funext i;fin_cases i <;> rfl

theorem six_value [NeZero (2:k)] (c : k) (a : Vec k 6) (x : Vec k 4) :
    eval (six.symm (a,x)) (cubic c)=dot a (values x)+c*(x 3)^3 := by
  simp only [cubic,map_add,map_mul,eval_C,eval_X]
  change a 2*x 1*x 1+a 1*x 1*x 0+a 0*x 0*x 0+a 5*x 3*x 1+a 3*x 3*x 0+
    2*(x 1*x 2*(a 4/2))+c*(x 3*x 3*x 3)=_
  simp only [values,dot,Fin.sum_univ_succ]
  dsimp
  field_simp [NeZero.ne (2:k)]
  ring

def physical (d : Vec k 5) (h : Vec k 2) (p : Vec k 3) : Vec k 10 := Fin.append d (Fin.append h p)

theorem five_value (c : k) (a : Vec k 5) (w : Vec k 2) (x : Vec k 3) :
    eval (physical a w x) (cubic c)=dot a (ternarySquareCentreMap x)+x 0*quad (hyperbolic k) w+c*(x 2)^3 := by
  simp only [cubic,map_add,map_mul,eval_C,eval_X]
  change a 0*x 0*x 0+a 1*x 0*x 1+a 2*x 1*x 1+a 3*x 2*x 0+a 4*x 2*x 1+
    2*(x 0*w 0*w 1)+c*(x 2*x 2*x 2)=_
  simp [ternarySquareCentreMap,hyperbolic,dot,quad,mulVec,dotProduct,Fin.sum_univ_succ]
  ring

/-- Both presentations delete the endpoint exactly when ternary
coordinates 0 and 1 both vanish, independently of the binary vector. -/
theorem common_mask [NeZero (2:k)] (y : Vec k 10) :
    ternarySquareCentreMap (back (m:=2) (back (m:=5) y))=0 ↔ values (six y).2=0 := by
  constructor
  · intro h
    have x : y 7=0 := sq_eq_zero_iff.mp (congrFun h 0)
    have z : y 8=0 := sq_eq_zero_iff.mp (congrFun h 2)
    funext i;fin_cases i <;> simp [six,values,x,z]
  · intro h
    have z : y 8=0 := sq_eq_zero_iff.mp (congrFun h 0)
    have x : y 7=0 := sq_eq_zero_iff.mp (congrFun h 2)
    change ![y 7^2,y 7*y 8,y 8^2,y 9*y 7,y 9*y 8]=0
    funext i;fin_cases i <;> simp [x,z]

end DimensionGrowth.SixOutputHyperbolic
