/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryOriginalRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeBlock
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilIsotropicComponent
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputFrame

/-! The tangential rows of the original opposite-scalar Hessian in
the count for a large ternary quadratic block, for a surjective presentation with arbitrary vertices. -/
public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth
variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)] {n m : ℕ}

/-- Differentiation in a tangential direction gives the same vector
that occurs in the zero-centre scalar calculation. -/
theorem largeTernary_tangentGradient {F : Poly k n} (hom : F.IsHomogeneous 3)
    (R : Vec k n →ₗ[k] (Vec k m × Vec k 3)) (M : Mat k m) (sym : M.IsSymm)
    (B : Fin m → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (C : Poly k 3) (ch : C.IsHomogeneous 3)
    (model : ∀ z,eval z F=quadricZeroCentreModel M B (fun t ↦ eval t C) (R z).1 (R z).2)
    (a : Vec k n) (tangent : (R a).2=0) (h : Vec k n) :
    a ⬝ᵥ gradientAt F h=(R a).1 ⬝ᵥ quadricZeroCentreShift M B (R h).1 (R h).2 := by
  have bz : quadricZeroCentreOutputs B 0=0 := by
    funext i
    simpa [quadricZeroCentreOutputs] using (bh i).eval_smul (0:k) (0:Vec k 3)
  have cz : eval (0:Vec k 3) C=0 := by simpa using ch.eval_smul (0:k) (0:Vec k 3)
  have az : eval a F=0 := by rw [model,quadricZeroCentreModel,tangent,bz,cz]; simp [dot]
  have neg : eval (a-h) F = -eval (h-a) F := by
    simpa [pow_succ] using
      hom.eval_smul (-1:k) (h-a)
  have delta := cubic_evenDifference hom a h
  rw [add_comm a h,neg,az,eval_polar_eq_dot_gradient,model,model] at delta
  simp only [map_add,map_sub,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,tangent,
    add_zero,sub_zero,mul_zero] at delta
  let x := (R h).1
  let d := (R a).1
  let t := (R h).2
  let b := quadricZeroCentreOutputs B t
  change t 0*((x+d) ⬝ᵥ M *ᵥ (x+d))+b ⬝ᵥ (x+d)+eval t C+
    -(t 0*((x-d) ⬝ᵥ M *ᵥ (x-d))+b ⬝ᵥ (x-d)+eval t C)=2*(a ⬝ᵥ gradientAt F h) at delta
  simp only [Matrix.mulVec_add,Matrix.mulVec_sub,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,
    sym.dotProduct_mulVec_comm (x:=x) (y:=d)] at delta
  change a ⬝ᵥ gradientAt F h = d ⬝ᵥ ((2*t 0) • (M *ᵥ x) + b)
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm d b]
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  linear_combination -delta

omit [NeZero (3:k)] in
private theorem ternaryOutput_add (B : Fin m → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (s t : Vec k 3) :
    quadricZeroCentreOutputs B (s+t)=quadricZeroCentreOutputs B s+jacobian B s *ᵥ t+quadricZeroCentreOutputs B t := by
  funext i
  let A := quadricHessian k 3 (B i)
  obtain ⟨sym,der,val⟩ := quadricHessian_spec (bh i)
  have diag (z : Vec k 3) : z ⬝ᵥ A *ᵥ z=2*eval z (B i) := val z
  have row : (jacobian B s).row i=A *ᵥ s := by
    funext j
    change eval s (pderiv j (B i))=_
    rw [der j]
    simp [linForm,Matrix.mulVec,dotProduct,A]
  have eq := diag (s+t)
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,sym.dotProduct_mulVec_comm (x:=s) (y:=t),
    diag,diag] at eq
  change eval (s+t) (B i)=eval s (B i)+(jacobian B s).row i ⬝ᵥ t+eval t (B i)
  rw [row,dotProduct_comm (A *ᵥ s) t]
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  linear_combination -eq

/-- Both the tangential block and all three mixed columns of the
Hessian are read at the original shift and with the original output quadrics. -/
theorem largeTernary_tangentHessian {F : Poly k n} (hom : F.IsHomogeneous 3)
    (R : Vec k n →ₗ[k] (Vec k m × Vec k 3)) (M : Mat k m) (sym : M.IsSymm)
    (B : Fin m → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (C : Poly k 3) (ch : C.IsHomogeneous 3)
    (model : ∀ z,eval z F=quadricZeroCentreModel M B (fun t ↦ eval t C) (R z).1 (R z).2)
    (a : Vec k n) (tangent : (R a).2=0) (h v : Vec k n) :
    a ⬝ᵥ hessian F h *ᵥ v=(R a).1 ⬝ᵥ
      ((2*(R h).2 0) • (M *ᵥ (R v).1)+(2*(R v).2 0) • (M *ᵥ (R h).1)+jacobian B (R h).2 *ᵥ (R v).2) := by
  have grad := largeTernary_tangentGradient hom R M sym B bh C ch model a tangent
  have expand := grad (h+v)
  rw [cubicGradient_add hom,dotProduct_add,dotProduct_add,grad,grad] at expand
  simp only [map_add,Prod.fst_add,Prod.snd_add,Pi.add_apply,quadricZeroCentreShift,mulVec_add,
    ternaryOutput_add B bh,dotProduct_add,dotProduct_smul,smul_eq_mul] at expand ⊢
  linear_combination expand

end DimensionGrowth
