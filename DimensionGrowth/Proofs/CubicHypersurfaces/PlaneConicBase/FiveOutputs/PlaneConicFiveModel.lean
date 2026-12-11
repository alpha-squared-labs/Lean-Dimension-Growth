/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Models
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputOriginalHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import Mathlib.Algebra.MvPolynomial.Funext

/-! Five independent quadrics with proportional restrictions to a plane
form the complete system spanned by its conic equation and the four
products of the plane equation with the normal coordinates. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n r : ℕ}

@[expose] def planeConicFiveValues (A : Mat k 3) (z : Vec k 4) : Vec k 5 :=
  Fin.cons (quad A (Fin.tail z)) (z 0 • z)

private theorem planeFrame (J : Vec k 3 →ₗ[k] Vec k 4) (inj : Function.Injective J) :
    ∃ (p : Vec k 4) (e : Vec k 4 ≃ₗ[k] Vec k 4),∀ z,e z=z 0 • p+J (Fin.tail z) := by
  have dim : finrank k J.range+1=finrank k (⊤ : Submodule k (Vec k 4)) := by
    rw [LinearMap.finrank_range_of_inj inj,finrank_top,finrank_fin_fun,finrank_fin_fun]
  obtain ⟨p,w,_,one,ker⟩ := relativeHyperplane_equation (le_top (a:=J.range)) dim
  rw [top_inf_eq] at ker
  let T := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 4 ↦ k) 0).smulRight p +
    J.comp (LinearMap.funLeft k k (@Fin.succ 3))
  have val (z) : T z=z 0 • p+J (Fin.tail z) := rfl
  have inject : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun z zero ↦ by
    have vanish : w (J (Fin.tail z))=0 := (ker.symm ▸ LinearMap.mem_range_self J (Fin.tail z) : J (Fin.tail z)∈w.ker)
    have head : z 0=0 := by simpa [val,map_add,map_smul,one,vanish] using congrArg w zero
    have tail : Fin.tail z=0 := inj (by simpa [val,head] using zero)
    funext i
    cases i using Fin.cases with
    | zero => exact head
    | succ j => exact congrFun tail j
  exact ⟨p,LinearEquiv.ofBijective T ⟨inject,LinearMap.injective_iff_surjective.mp inject⟩,val⟩

/-- In the frame of a marked plane the independent outputs project from its
conic equation and the four multiples of the plane equation. The transpose
is injective on coefficient vectors. -/
theorem planeConic_markedProjection [Infinite k] [NeZero (2:k)] {f : ℕ} (M : NormalForms k 4 f)
    (J : Vec k 3 →ₗ[k] Vec k 4) (A : Mat k 3) (inj : Function.Injective J)
    (plane : ∀ i,∃ c : k,∀ x,eval (J x) (M.outputs i)=c*quad A x) :
    ∃ (e : Vec k 4 ≃ₗ[k] Vec k 4) (N : Matrix (Fin f) (Fin 5) k),
      (∀ y,e (Fin.cons 0 y)=J y) ∧ Function.Injective Nᵀ.mulVecLin ∧
      ∀ z,M.mapValue (e z)=N*ᵥplaneConicFiveValues A z := by
  choose c eq using plane
  obtain ⟨p,e,frame⟩ := planeFrame J inj
  let b (i : Fin f) := (J.toMatrix')ᵀ *ᵥ (quadricHessian k 4 (M.outputs i) *ᵥ p)
  let N : Matrix (Fin f) (Fin 5) k := fun i ↦ Fin.cons (c i) (Fin.cons (eval p (M.outputs i)) (b i))
  have tensor (z : Vec k 4) : M.mapValue (e z)=N*ᵥplaneConicFiveValues A z := by
    funext i
    have cross : (quadricHessian k 4 (M.outputs i) *ᵥ p) ⬝ᵥ J (Fin.tail z)=b i ⬝ᵥ Fin.tail z := by
      rw [← J.toMatrix'_mulVec, dotProduct_comm (b i),dotProduct_transpose_mulVec]
    change eval (e z) (M.outputs i)=_
    rw [frame,add_comm,quadric_normalIncrement (M.quadratic i),eq,(M.quadratic i).eval_smul,
      mulVec_smul,smul_dotProduct,cross]
    change _ = N i ⬝ᵥ planeConicFiveValues A z
    simp [N,planeConicFiveValues,dotProduct,Fin.sum_univ_succ,smul_eq_mul,Fin.tail]
    ring
  have transform (z u) : dot u (M.mapValue (e z))=dot (Nᵀ*ᵥu) (planeConicFiveValues A z) := by
    rw [tensor]
    change u ⬝ᵥ (N*ᵥ_)=(Nᵀ*ᵥu) ⬝ᵥ _
    rw [dotProduct_comm (Nᵀ*ᵥu),dotProduct_transpose_mulVec]
  have out : Function.Injective Nᵀ.mulVecLin := (injective_iff_map_eq_zero _).mpr fun u zero ↦ by
    apply M.independent.fintypeLinearCombination_injective
    rw [map_zero]
    apply MvPolynomial.funext
    intro z
    have val := transform (e.symm z) u
    rw [e.apply_symm_apply,show Nᵀ*ᵥu=0 from zero,show dot (0 : Vec k 5) _=0 from zero_dotProduct _] at val
    simpa [Fintype.linearCombination_apply,smul_eq_C_mul,dot,NormalForms.mapValue,dotProduct] using val
  exact ⟨e,N,fun y ↦ by simp [frame,Fin.tail_cons],out,tensor⟩

/-- A prescribed marked plane and conic retain their normal coordinates
on the plane under the change to the five standard outputs. -/
theorem planeConicFive_markedCoordinates_of_infinite [Infinite k] [NeZero (2:k)] (M : NormalForms k 4 5)
    (J : Vec k 3 →ₗ[k] Vec k 4) (A : Mat k 3) (inj : Function.Injective J)
    (plane : ∀ i,∃ c : k,∀ x,eval (J x) (M.outputs i)=c*quad A x) :
    ∃ (e : Vec k 4 ≃ₗ[k] Vec k 4) (T : Vec k 5 ≃ₗ[k] Vec k 5),
      (∀ y,e (Fin.cons 0 y)=J y) ∧
      ∀ z u,dot u (M.mapValue (e z))=dot (T u) (planeConicFiveValues A z) := by
  obtain ⟨e,N,marked,out,tensor⟩ := planeConic_markedProjection M J A inj plane
  refine ⟨e,LinearEquiv.ofBijective Nᵀ.mulVecLin ⟨out,LinearMap.injective_iff_surjective.mp out⟩,marked,?_⟩
  intro z u
  rw [tensor]
  change u ⬝ᵥ (N*ᵥ_)=(Nᵀ*ᵥu) ⬝ᵥ _
  rw [dotProduct_comm (Nᵀ*ᵥu),dotProduct_transpose_mulVec]

/-- Marked coordinates for the number-field presentation. -/
theorem planeConicFive_markedCoordinates [CharZero k] (M : NormalForms k 4 5)
    (J : Vec k 3 →ₗ[k] Vec k 4) (A : Mat k 3) (inj : Function.Injective J)
    (plane : ∀ i,∃ c : k,∀ x,eval (J x) (M.outputs i)=c*quad A x) :
    ∃ (e : Vec k 4 ≃ₗ[k] Vec k 4) (T : Vec k 5 ≃ₗ[k] Vec k 5),
      (∀ y,e (Fin.cons 0 y)=J y) ∧
      ∀ z u,dot u (M.mapValue (e z))=dot (T u) (planeConicFiveValues A z) :=
  planeConicFive_markedCoordinates_of_infinite M J A inj plane

/-- The original normal-coordinate and output-coordinate changes are both
invertible. The ternary conic keeps its rank, including for a double line. -/
theorem planeConicFive_normalCoordinates [CharZero k] (M : NormalForms k 4 5)
    (shape : M.vanishesOnPlaneConic r) : ∃ (A : Mat k 3) (e : Vec k 4 ≃ₗ[k] Vec k 4)
      (T : Vec k 5 ≃ₗ[k] Vec k 5),A.IsSymm ∧ r≤A.rank ∧
      ∀ z u,dot u (M.mapValue (e z))=dot (T u) (planeConicFiveValues A z) := by
  obtain ⟨J,A,inj,sym,rank,plane⟩ := shape
  obtain ⟨e,T,_,values⟩ := planeConicFive_markedCoordinates M J A inj plane
  exact ⟨A,e,T,sym,rank,values⟩

/-- The residual and the five outputs transform in the same frame. -/
theorem planeConicFive_framePresentation (F : Poly k n) (M : NormalForms k 4 5) (model : M.hasModel F)
    (A : Mat k 3) (e : Vec k 4 ≃ₗ[k] Vec k 4) (T : Vec k 5 ≃ₗ[k] Vec k 5)
    (change : ∀ z u,dot u (M.mapValue (e z))=dot (T u) (planeConicFiveValues A z)) :
    presents F (fun z : Vec k 5 × Vec k 4 ↦ dot z.1 (planeConicFiveValues A z.2)+eval z.2 (linearPullback e.toLinearMap M.residual)) := by
  obtain ⟨L,onto,form⟩ := model
  let B := T.prodCongr e.symm
  refine ⟨B.toLinearMap.comp L,B.surjective.comp onto,fun x ↦ ?_⟩
  rw [form]
  change _=dot (T (L x).1) (planeConicFiveValues A (e.symm (L x).2))+eval (e.symm (L x).2) (linearPullback e.toLinearMap M.residual)
  simp only [eval_linearPullback,←change,e.apply_symm_apply,LinearEquiv.coe_toLinearMap]

/-- A five-output plane-conic presentation admits its standard model
through a surjective map from the original variables, with an arbitrary
homogeneous quaternary residual. -/
theorem planeConicFive_presentation [CharZero k] (F : Poly k n) (M : NormalForms k 4 5)
    (model : M.hasModel F) (shape : M.vanishesOnPlaneConic r) :
    ∃ (A : Mat k 3) (G : Poly k 4),A.IsSymm ∧ r≤A.rank ∧ G.IsHomogeneous 3 ∧
      presents F (fun z : Vec k 5 × Vec k 4 ↦ dot z.1 (planeConicFiveValues A z.2)+eval z.2 G) := by
  obtain ⟨A,e,T,sym,rank,change⟩ := planeConicFive_normalCoordinates M shape
  exact ⟨A,_,sym,rank,homogeneous_linearPullback e.toLinearMap M.cubic,
    planeConicFive_framePresentation F M model A e T change⟩

end DimensionGrowth
