/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicHyperplaneQuadraticExtension
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinarySectionDiscriminant
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.CommonTransverseRadicals
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Exact Hessian pairings of a cubic written as a boundary cubic plus
a linear equation times a quadratic. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] {m n : ℕ}

/-- On a boundary-vertex direction, the transverse Hessian is the pairing
of the quadratic after the explicit shear of the other argument. -/
theorem cubicBoundary_quadraticPair (C : Poly k m) (Y : Module.Dual k (Vec k n))
    (Z : Vec k n →ₗ[k] Vec k m) {D : Poly k n} (hD : D.IsHomogeneous 2)
    {F : Poly k n} (eq : F=linearPullback Z C+functionalPolynomial Y*D)
    (p v w : Vec k n) (yv : Y v=0) (zv : Z v=0) :
    w ⬝ᵥ hessian F p *ᵥ v =
      Y p*(w ⬝ᵥ quadricHessian k n D *ᵥ v)+Y w*(p ⬝ᵥ quadricHessian k n D *ᵥ v) := by
  let d (x : Vec k n) : Derivation k (Poly k n) (Poly k n) := ∑ i,x i • pderiv i
  have der (x P) : d x P=polar P x := by simp [d,polar]
  have lin (x : Vec k n) : polar (functionalPolynomial Y) x=MvPolynomial.C (Y x) := by
    rw [polar_homogeneous_one (functionalPolynomial_hom Y),eval_functionalPolynomial]
  have fp : polar F v=functionalPolynomial Y*polar D v := by
    rw [←der,eq,map_add,Derivation.leibniz]
    simp only [der,polar_linearPullback,zv,lin,yv,map_zero,smul_eq_mul]
    simp [polar]
  have hL : (polar D v).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ by
    rw [smul_eq_C_mul]
    exact (show (pderiv i D).IsHomogeneous 1 from hD.pderiv).C_mul _
  have val (x) : eval x (polar D v)=x ⬝ᵥ quadricHessian k n D *ᵥ v := by
    rw [eval_polar_eq_dot_gradient,(quadricHessian_spec hD).1.dotProduct_mulVec_comm (x:=x)]
    apply congrArg (v ⬝ᵥ ·)
    funext i
    change eval x (pderiv i D)=_
    rw [(quadricHessian_spec hD).2.1]
    simp [linForm,mulVec,dotProduct]
  rw [hessian_doublePolar,fp,←der,Derivation.leibniz]
  simp only [der,lin,polar_homogeneous_one hL,smul_eq_mul,map_add,map_mul,eval_C,eval_functionalPolynomial,val]
  ring

/-- At a transverse point, the restricted radical is exactly the radical
of the actual quadratic on the common kernel. -/
theorem cubicBoundary_restrictedRadical (C : Poly k m) (Y : Module.Dual k (Vec k n))
    (Z : Vec k n →ₗ[k] Vec k m) {D : Poly k n} (hD : D.IsHomogeneous 2)
    {F : Poly k n} (eq : F=linearPullback Z C+functionalPolynomial Y*D)
    (p : Vec k n) (live : Y p≠0) :
    restrictedMatrixRadical (hessian F p) (Y.prod Z).ker=restrictedMatrixRadical (quadricHessian k n D) (Y.prod Z).ker := by
  ext v
  rw [mem_restrictedMatrixRadical,mem_restrictedMatrixRadical]
  apply and_congr_right
  intro hv
  apply forall_congr'
  intro w
  apply forall_congr'
  intro hw
  have yp : Y v=0 := congrArg Prod.fst (show (Y.prod Z) v=0 from hv)
  have zp : Z v=0 := congrArg Prod.snd (show (Y.prod Z) v=0 from hv)
  have yw : Y w=0 := congrArg Prod.fst (show (Y.prod Z) w=0 from hw)
  change w ⬝ᵥ hessian F p *ᵥ v=0 ↔ w ⬝ᵥ quadricHessian k n D *ᵥ v=0
  rw [cubicBoundary_quadraticPair C Y Z hD eq p v w yp zp,yw,zero_mul,add_zero,mul_eq_zero]
  simp [live]

end DimensionGrowth
