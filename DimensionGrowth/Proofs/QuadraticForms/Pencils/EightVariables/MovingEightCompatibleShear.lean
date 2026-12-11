/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightPairCentre
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalCubicMatrixGraph
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The compatible binary residual in the moving-pencil count in eight effective variables. All
identities and coordinate changes are over the given field. The two coordinate variables are
relatively prime, so both residuals have the same homogeneous linear quotient. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth.MovingEightPair
variable {k : Type} [Field k]

/-- The polynomial test `πₜ(b(t)) = H(t) πₜ(b*)` with a specified ground-field vector. -/
def compatibleBinary (b : Fin 2 → Poly k 2) (H : Poly k 2) (v : Vec k 2) : Prop :=
  X 0*b 1 - X 1*b 0 = H*(X 0*C (v 1)-X 1*C (v 0))

/-- The same linear form works for the two binary polynomial identities,
including when one or both residuals vanish. -/
theorem compatibleBinary_linear {b : Fin 2 → Poly k 2} {H : Poly k 2} (v : Vec k 2)
    (hb : ∀ i, (b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2) (test : compatibleBinary b H v) :
    ∃ J : Poly k 2, J.IsHomogeneous 1 ∧ ∀ i, b i - H*C (v i) = X i*J := by
  let B i := b i-H*C (v i)
  have cross : X 0 * B 1 = X 1 * B 0 := by
    dsimp [B]; unfold compatibleBinary at test; linear_combination test
  have prime := MvPolynomial.prime_X (R:=k) (i:=(0 : Fin 2))
  have divides : X 0 ∣ B 0 := (prime.dvd_or_dvd (cross ▸ dvd_mul_right (X 0) (B 1))).resolve_left
    (by rw [MvPolynomial.X_dvd_X]; decide)
  obtain ⟨A,eqn⟩ := divides
  have degree : (B 0).IsHomogeneous 2 := (hb 0).sub (mul_comm (C (v 0)) H ▸ hH.C_mul (v 0))
  let J := homogeneousComponent 1 A
  have projection := congrArg (homogeneousComponent 2) (eqn.trans (mul_comm ..))
  rw [homogeneousComponent_eq_self degree,component_mul_form (isHomogeneous_X k (0 : Fin 2))] at projection
  have left : B 0 = X 0*J := by simpa [J,mul_comm] using projection
  have right : B 1 = X 1*J := by
    apply mul_left_cancel₀ (X_ne_zero (0 : Fin 2))
    rw [cross,left]; ring
  exact ⟨J,homogeneousComponent_mem 1 A,fun i ↦ by fin_cases i; exact left; exact right⟩

/-- Send the original scalar and common radical coordinates to the normalized
ones by adding `J(t)` and `a·b*`, respectively. -/
def shearValues (v j : Vec k 2) (w : Vec k 8) : Vec k 8 :=
  ![w 0,w 1,w 2+w 0*v 0+w 1*v 1,w 3,w 4,w 5+j 0*w 3+j 1*w 4,w 6,w 7]

def compatibleShear (v j : Vec k 2) : Vec k 8 ≃ₗ[k] Vec k 8 where
  toFun := shearValues v j
  invFun := shearValues (-v) (-j)
  left_inv w := by funext i; fin_cases i <;> simp [shearValues] <;> ring
  right_inv w := by funext i; fin_cases i <;> simp [shearValues] <;> ring
  map_add' u w := by funext i; fin_cases i <;> simp [shearValues] <;> ring
  map_smul' c w := by funext i; fin_cases i <;> simp [shearValues] <;> ring

private theorem inverse_append (v j : Vec k 2) (a : Vec k 3) (y : Vec k 5) :
    (compatibleShear v j).symm (Fin.append a y) =
      Fin.append ![a 0,a 1,a 2-a 0*v 0-a 1*v 1]
        ![y 0,y 1,y 2-j 0*y 0-j 1*y 1,y 3,y 4] := by
  let old := Fin.append a y
  have front (i : Fin 3) : old (i.castAdd 5)=a i := Fin.append_left a y i
  have back (i : Fin 5) : old (i.natAdd 3)=y i := Fin.append_right a y i
  change shearValues (-v) (-j) old = _
  have expand : old = ![a 0,a 1,a 2,y 0,y 1,y 2,y 3,y 4] := by
    funext i
    cases i using Fin.addCases (m:=3) (n:=5) with
    | left i => rw [front]; fin_cases i <;> rfl
    | right i => rw [back]; fin_cases i <;> rfl
  rw [expand]
  funext i
  cases i using Fin.addCases (m:=3) (n:=5) with
  | left i => rw [Fin.append_left]; fin_cases i <;> simp [shearValues]; ring
  | right i => rw [Fin.append_right]; fin_cases i <;> simp [shearValues]; ring

/-- Pullback by the inverse shear gives the `b = 0` presentation with the
same `H`, binary pencil and residual coefficients in every characteristic. -/
theorem compatibleBinary_normalize {F : Poly k 8} (P : Pencil k 2) (b : Fin 2 → Poly k 2)
    (H : Poly k 2) (v : Vec k 2) (hb : ∀ i, (b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2)
    (test : compatibleBinary b H v)
    (model : ∀ (a : Vec k 3) (y : Vec k 5), eval (Fin.append a y) F = dot a (output b H y)+remainder P y) :
    ∃ j : Vec k 2, (∀ i, b i - H*C (v i) = X i * linForm j) ∧
      ∀ (a : Vec k 3) (y : Vec k 5), eval ((compatibleShear v j).symm (Fin.append a y)) F =
        dot a (output 0 H y) + remainder P y := by
  obtain ⟨J,hJ,factor⟩ := compatibleBinary_linear v hb hH test
  obtain ⟨j,rfl⟩ := homogeneous_one hJ
  refine ⟨j,factor,?_⟩
  intro a y
  have atPoint (i : Fin 2) : eval (normal y) (b i) = eval (normal y) H*v i +
      normal y i*(j 0*y 0+j 1*y 1) := by
    have eq := congrArg (eval (normal y)) (factor i)
    simp [linForm,Fin.sum_univ_two] at eq
    simpa [normal] using sub_eq_iff_eq_add.mp eq |>.trans (add_comm ..)
  rw [inverse_append,model]
  simp [output,normal,remainder,dot,Fin.sum_univ_three,Fin.sum_univ_two]
  have row₀ := atPoint 0
  have row₁ := atPoint 1
  simp [normal] at row₀ row₁
  rw [row₀,row₁]
  ring

/-- Compose the inverse shear with an existing frame for the original cubic,
so the normalized equation can be used directly in `original_eq_centre`. -/
theorem compatibleBinary_frame {F : Poly k 8} (e : Vec k 8 ≃ₗ[k] Vec k 8) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (v : Vec k 2) (hb : ∀ i, (b i).IsHomogeneous 2)
    (hH : H.IsHomogeneous 2) (test : compatibleBinary b H v)
    (model : ∀ (a : Vec k 3) (y : Vec k 5), eval (e (Fin.append a y)) F = dot a (output b H y)+remainder P y) :
    ∃ j : Vec k 2, (∀ i, b i-H*C (v i) = X i*linForm j) ∧ ∀ (a : Vec k 3) (y : Vec k 5),
      eval (((compatibleShear v j).symm.trans e) (Fin.append a y)) F = dot a (output 0 H y)+remainder P y := by
  obtain ⟨j,form,eqn⟩ := compatibleBinary_normalize (F:=linearPullback e.toLinearMap F) P b H v hb hH test
    (fun a y ↦ (eval_linearPullback _ _ _).trans (model a y))
  exact ⟨j,form,fun a y ↦ (eval_linearPullback e.toLinearMap _ _).symm.trans (eqn a y)⟩

end DimensionGrowth.MovingEightPair
