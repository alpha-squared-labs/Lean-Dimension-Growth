/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.FourMovingRawFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TernaryPolarPencil

/-! The coefficient quadrics in a moving frame and the binary linear
shear which absorbs the final quadratic coefficient of the cross variable. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] {m r : ℕ}

@[expose] def output (P : Pencil k m) : Vec k m →ₗ[k] Poly k 2 :=
  Fintype.linearCombination k P.b

theorem output_homogeneous (P : Pencil k m) (v : Vec k m) : (P.output v).IsHomogeneous 2 := by
  change (∑ i,v i • P.b i).IsHomogeneous 2
  exact IsHomogeneous.sum _ _ _ (fun i _ ↦ by rw [smul_eq_C_mul]; exact (P.bquad i).C_mul _)

theorem output_eval (P : Pencil k m) (v : Vec k m) (t : Vec k 2) :
    eval t (P.output v)=(fun i ↦ eval t (P.b i)) ⬝ᵥ v := by
  simp [output,Fintype.linearCombination_apply,smul_eq_C_mul,dotProduct,mul_comm]

theorem output_eval_frame (P : Pencil k m) (J : Vec k r →ₗ[k] Vec k m) (t : Vec k 2) (a : Vec k r) :
    eval t (P.output (J a))=a ⬝ᵥ (fun i ↦ eval t (P.output (J (Pi.single i 1)))) := by
  let B := Pi.basisFun k (Fin r)
  let f := ((aeval (R:=k) t).toLinearMap.comp P.output).comp J
  change f a=∑ i,a i*f (Pi.single i 1)
  calc
    _ = f (∑ i,B.repr a i • B i) := congrArg f (B.sum_repr a).symm
    _ = _ := by simp [B]

/-- Express minus a binary quadratic as the dot product of t with
two linear forms of t. Their polynomial forms also give the correction
to the binary cubic in the model. -/
theorem binaryOutput_shear [NeZero (2:k)] (Q : Poly k 2) (quadQ : Q.IsHomogeneous 2) :
    ∃ (T : Vec k 2 →ₗ[k] Vec k 2) (l : Fin 2 → Poly k 2),
      (∀ i,(l i).IsHomogeneous 1) ∧ (∀ t i,eval t (l i)=(T t) i) ∧ ∀ t,T t ⬝ᵥ t= -eval t Q := by
  let H := quadricHessian k 2 Q
  let M := -(2:k)⁻¹ • H
  refine ⟨M.mulVecLin,fun i ↦ linForm (M i),fun i ↦ IsHomogeneous.sum _ _ _ (fun j _ ↦ (isHomogeneous_X k j).C_mul _),
    fun t i ↦ by simp [linForm,mulVec,dotProduct],?_⟩
  intro t
  change M *ᵥ t ⬝ᵥ t=_
  rw [dotProduct_comm]
  change t ⬝ᵥ (-(2:k)⁻¹ • H) *ᵥ t=_
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,show t ⬝ᵥ H *ᵥ t=2*eval t Q from (quadricHessian_spec quadQ).2.2 t]
  field_simp [NeZero.ne (2:k)]

/-- Restrict the residual matrix to a two-variable frame while carrying
the quadratic and cubic coefficients of the final expansion. -/
theorem outputResidualPencil (P : Pencil k m) (X : Vec k r →ₗ[k] Vec k m) (C' : Poly k 2)
    (homC : C'.IsHomogeneous 3) :
    ∃ Q : Pencil k r, (∀ t,Q.matrix t=P.restrictedMember X t) ∧
      (∀ i,Q.b i=P.output (X (Pi.single i 1))) ∧ Q.C=C' := by
  let B := X.toMatrix'
  let N (A : Mat k m) := Bᵀ*A*B
  have sym (A : Mat k m) (h : A.IsSymm) : (N A).IsSymm := by
    change (Bᵀ*A*B)ᵀ=Bᵀ*A*B
    simp only [transpose_mul,transpose_transpose,h.eq,Matrix.mul_assoc]
  let Q : Pencil k r := ⟨N P.M₀,N P.M₁,sym _ P.sym₀,sym _ P.sym₁,fun i ↦ P.output (X (Pi.single i 1)),
    fun _ ↦ P.output_homogeneous _,C',homC⟩
  refine ⟨Q,fun t ↦ ?_,fun _ ↦ rfl,rfl⟩
  change t 0 • (Bᵀ*P.M₀*B)+t 1 • (Bᵀ*P.M₁*B)=Bᵀ*(t 0 • P.M₀+t 1 • P.M₁)*B
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul]

end DimensionGrowth.Pencil
