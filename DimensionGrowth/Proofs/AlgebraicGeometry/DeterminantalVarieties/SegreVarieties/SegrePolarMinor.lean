/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSegreResidual
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-! Four mixed polars of a Segre cubic on its free plane. Testing the
two binary blocks gives the square of a four-normal determinant. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.SegrePolar
variable {k : Type} [Field k] {n : ℕ}

def outer (a b : Vec k 2) : Vec k 4 := ![a 0*b 0,a 0*b 1,a 1*b 0,a 1*b 1]
def first (z : Vec k 4) : Vec k 2 := ![z 0,z 1]
def last (z : Vec k 4) : Vec k 2 := ![z 2,z 3]

def normalMatrix (L : Vec k n →ₗ[k] Vec k 4 × Vec k 4) :=
  ((LinearMap.snd k (Vec k 4) (Vec k 4)).comp L).toMatrix'
def freeMatrix (L : Vec k n →ₗ[k] Vec k 4 × Vec k 4) :=
  ((LinearMap.fst k (Vec k 4) (Vec k 4)).comp L).toMatrix'
theorem normalMatrix_apply (L : Vec k n →ₗ[k] Vec k 4 × Vec k 4) (x) :
    normalMatrix L *ᵥ x=(L x).2 := LinearMap.toMatrix'_mulVec _ _
theorem freeMatrix_apply (L : Vec k n →ₗ[k] Vec k 4 × Vec k 4) (x) :
    freeMatrix L *ᵥ x=(L x).1 := LinearMap.toMatrix'_mulVec _ _

theorem freePolar [CharZero k] {F : Poly k n} {L : Vec k n →ₗ[k] Vec k 4 × Vec k 4}
    {G : Vec k 4 → k} (form : ∀ x,eval x F=dot (L x).1 (segreFourValues (L x).2)+G (L x).2)
    {v : Vec k n} (hv : (L v).2=0) (x : Vec k n) :
    eval x (polar F v)=dot (L v).1 (segreFourValues (L x).2) := by
  let a := dot (L v).1 (segreFourValues (L x).2)
  obtain ⟨f,value,slope⟩ := affineLine_polar_evaluation F x v
  have eq : f=Polynomial.C (eval x F)+Polynomial.X*Polynomial.C a := by
    apply Polynomial.funext
    intro t
    rw [value,form,form x,map_add,map_smul]
    change dot ((L x).1+t • (L v).1) (segreFourValues ((L x).2+t • (L v).2))+
      G ((L x).2+t • (L v).2)=_
    rw [hv,smul_zero,add_zero]
    change ((L x).1+t • (L v).1) ⬝ᵥ _ + _ = _
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
    simp only [Polynomial.eval_add, Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X]
    change _ = (L x).1 ⬝ᵥ _ + _ + t*((L v).1 ⬝ᵥ _)
    ring
  simpa [eq,a] using (slope 0).symm

theorem mixedHessian [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {L : Vec k n →ₗ[k] Vec k 4 × Vec k 4} {G : Vec k 4 → k}
    (form : ∀ x,eval x F=dot (L x).1 (segreFourValues (L x).2)+G (L x).2)
    (v : Vec k n) (hv : normalMatrix L *ᵥ v=0) (x y : Vec k n)
    (hy : first (normalMatrix L *ᵥ y)=0) :
    x ⬝ᵥ hessian F v *ᵥ y =
      outer (first (normalMatrix L *ᵥ x)) (last (normalMatrix L *ᵥ y)) ⬝ᵥ (freeMatrix L *ᵥ v) := by
  rw [normalMatrix_apply] at hv hy
  simp only [normalMatrix_apply,freeMatrix_apply]
  let q (z : Vec k n) := dot (L v).1 (segreFourValues (L z).2)
  have diag (z) : z ⬝ᵥ hessian F v *ᵥ z = 2*q z := by
    rw [show q z=eval z (polar F v) from (freePolar form hv z).symm,←cubicHessianMap_apply hom]
    exact (quadricHessian_spec (cubicPolar_homogeneous hom v)).2.2 _
  have pol : x ⬝ᵥ hessian F v *ᵥ y = q (x+y)-q x-q y := by
    have eq := diag (x+y)
    simp only [mulVec_add,add_dotProduct,dotProduct_add] at eq
    rw [show y ⬝ᵥ hessian F v *ᵥ x=x ⬝ᵥ hessian F v *ᵥ y from (hessian_isSymm F v).dotProduct_mulVec_comm] at eq
    apply mul_left_cancel₀ (NeZero.ne (2:k))
    linear_combination eq - diag x - diag y
  have y₀ : (L y).2 0=0 := congrFun hy 0
  have y₁ : (L y).2 1=0 := congrFun hy 1
  rw [pol]
  simp [q,map_add,segreFourValues,dot,dotProduct,Fin.sum_univ_four,outer,first,last,y₀,y₁]
  ring

def crossMatrix (A B : Mat k 2) : Mat k 4 :=
  Matrix.of ![outer (A.col 0) (B.col 0),outer (A.col 0) (B.col 1),
    outer (A.col 1) (B.col 0),outer (A.col 1) (B.col 1)]

theorem crossMatrix_det (A B : Mat k 2) : (crossMatrix A B).det=(A.det*B.det)^2 := by
  simp [crossMatrix,outer,Matrix.col,det_fin_four,det_fin_two]
  ring

def mixedRows (F : Poly k n) (x y : Fin 2 → Vec k n) : Matrix (Fin 4) (Fin n) k :=
  Matrix.of ![hessian F (x 0) *ᵥ y 0,hessian F (x 0) *ᵥ y 1,
    hessian F (x 1) *ᵥ y 0,hessian F (x 1) *ᵥ y 1]

theorem mixedRows_minor [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (W U : Matrix (Fin 4) (Fin n) k) (sur : Function.Surjective W.mulVec)
    (values : ∀ v, W *ᵥ v=0 → ∀ x y,first (W *ᵥ y)=0 →
      x ⬝ᵥ hessian F v *ᵥ y = outer (first (W *ᵥ x)) (last (W *ᵥ y)) ⬝ᵥ (U *ᵥ v))
    (x y : Fin 2 → Vec k n) (hy : ∀ j,first (W *ᵥ y j)=0)
    (d : Fin 4 ⊕ Fin 4 → Fin n) :
    let A : Mat k 2 := Matrix.of fun i j ↦ first (W *ᵥ x j) i
    let B : Mat k 2 := Matrix.of fun i j ↦ last (W *ᵥ y j) i
    rowMinor (fromRows W (mixedRows F x y)) d=(A.det*B.det)^2*rowMinor (fromRows W U) d := by
  intro A B
  rw [←crossMatrix_det]
  apply rowMinor_restrictedRows _ sur
  intro v hv
  have row (i j : Fin 2) : (hessian F (x i) *ᵥ y j) ⬝ᵥ v =
      outer (A.col i) (B.col j) ⬝ᵥ (U *ᵥ v) :=
    (dotProduct_comm ..).trans ((cubicHessian_triple_swap hom (x i) v (y j)).trans
      (values v hv (x i) (y j) (hy j)))
  funext i
  fin_cases i
  · exact row 0 0
  · exact row 0 1
  · exact row 1 0
  · exact row 1 1

end DimensionGrowth.SegrePolar
