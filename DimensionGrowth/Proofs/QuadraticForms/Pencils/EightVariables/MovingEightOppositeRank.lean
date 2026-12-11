/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeBlock
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightPairCentre
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightHessianBlock

/-! Opposite-scalar ranks for geometric displacements in the coefficient-first
coordinates of the actual endpoint pair. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth.MovingEightOpposite
open MovingEightHessian
variable {k : Type} [Field k]

private def coefficientFrame : Vec k 8 ≃ₗ[k] Vec k 8 where
  toFun z := ![z 5,z 6,z 7,z 0,z 1,z 2,z 3,z 4]
  invFun h := ![h 3,h 4,h 5,h 6,h 7,h 0,h 1,h 2]
  left_inv z := by funext i; fin_cases i <;> rfl
  right_inv z := by funext i; fin_cases i <;> rfl
  map_add' y z := by funext i; fin_cases i <;> rfl
  map_smul' c z := by funext i; fin_cases i <;> rfl

private theorem normalized_equation [Infinite k] {F : Poly k 8} (P : Pencil k 2) (b : Fin 2 → Poly k 2)
    (H : Poly k 2) (model : ∀ a y, eval (Fin.append a y) F = dot a (MovingEightPair.output b H y)+MovingEightPair.remainder P y) :
    linearPullback coefficientFrame.toLinearMap F=equation P b H := by
  apply MvPolynomial.funext
  intro z
  have pack : coefficientFrame z=Fin.append (![z 5,z 6,z 7] : Vec k 3) (![z 0,z 1,z 2,z 3,z 4] : Vec k 5) := by
    funext i
    cases i using Fin.addCases (m:=3) (n:=5) with
    | left i => rw [Fin.append_left]; fin_cases i <;> rfl
    | right i => rw [Fin.append_right]; fin_cases i <;> rfl
  rw [eval_linearPullback,LinearEquiv.coe_toLinearMap,pack,model,evalEquation]
  simp [MovingEightPair.output,MovingEightPair.remainder,MovingEightPair.normal,coordinates,dot,Fin.sum_univ_three,Fin.sum_univ_two]
  ring

private theorem polar_blocks (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (z : Vec k 8) :
    let A := hessian (equation P b H) z
    let p := (![z 0,z 1] : Vec k 2)
    A.submatrix high low=movingEightOutputJacobian b H p (z 2) ∧
    A.submatrix mid mid=(2:k) • P.matrix p ∧
    (∀ i j,A (high i) (high j)=0) ∧ (∀ i j,A (high i) (mid j)=0) := by
  intro A p
  have sym := hessian_isSymm (equation P b H) z
  refine ⟨?_,?_,?_,?_⟩
  · ext i j
    change hessian (equation P b H) z (high i) (low j)=_
    rw [←sym.apply]
    change eval z (pderiv (low j) (pderiv (high i) (equation P b H))) = _
    rw [dHigh]
    fin_cases i <;> fin_cases j <;> simp (disch := decide) [p,low,movingEightOutputJacobian,pderiv_X,
      binary_zero,binary_one,binary_away,evalBinary]
  · ext i j
    have s₀ := P.sym₀.apply (0 : Fin 2) 1
    have s₁ := P.sym₁.apply (0 : Fin 2) 1
    fin_cases i <;> fin_cases j <;> simp (disch := decide) [A,p,hessian,mid,equation,member,Pencil.matrix,
      pderiv_X,Pi.single_apply,binary_away,s₀,s₁] <;> ring
  · intro i j
    change eval z (pderiv (high i) (pderiv (high j) (equation P b H)))=0
    rw [dHigh]
    fin_cases i <;> fin_cases j <;> simp (disch := decide) [high,pderiv_X,binary_away]
  · intro i j
    change hessian (equation P b H) z (high i) (mid j)=0
    rw [←sym.apply]
    change eval z (pderiv (mid j) (pderiv (high i) (equation P b H)))=0
    rw [dHigh]
    fin_cases i <;> fin_cases j <;> simp (disch := decide) [mid,pderiv_X,binary_away]

/-- The geometric rank of the Hessian at the specified original displacement
dominates twice the cross rank plus the rank on the binary pencil plane. -/
theorem shift_rank [Infinite k] [NeZero (2:k)] {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (model : ∀ a y, eval (Fin.append a y) F =
      dot a (MovingEightPair.output b H y)+MovingEightPair.remainder P y) (h : Vec k 8) :
    2*(movingEightOutputJacobian b H ![h 3,h 4] (h 5)).rank+(P.matrix ![h 3,h 4]).rank ≤ (hessian F h).rank := by
  let z := coefficientFrame.symm h
  obtain ⟨mix,diag,zero,perp⟩ := polar_blocks P b H z
  have cap := bordered_rank (hessian (equation P b H) z) (hessian_isSymm ..) high low mid zero perp
  rw [mix,diag,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (NeZero.ne (2:k))),
    ←normalized_equation P b H model,cubicHessian_rank_surjectivePullback _ coefficientFrame.surjective hom] at cap
  rw [show coefficientFrame.toLinearMap z=h from coefficientFrame.apply_symm_apply _] at cap
  exact cap

end DimensionGrowth.MovingEightOpposite
