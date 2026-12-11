/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap

/-! The derivative of a free polar depends on three linear combinations
of its five coefficients. Every Hessian kernel of rank at least seven
therefore lies inside the free space, including the original vertex. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.FiveSingleLine

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

def freeGradient (z : Vec k 3) : Vec k 5 →ₗ[k] Vec k 3 :=
  (Matrix.of ![![2*z 0,z 1,0,z 2,0],![0,z 0,2*z 1,0,z 2],![0,0,0,z 0,z 1]]).mulVecLin

omit [CharZero k] in
private theorem coefficient_increment (a : Vec k 5) (x y : Vec k 3) :
    dot a (ternarySquareCentreMap (x+y))=dot a (ternarySquareCentreMap x)+
      (freeGradient y a) ⬝ᵥ x+dot a (ternarySquareCentreMap y) := by
  simp [freeGradient,ternarySquareCentreMap,dot,dotProduct,mulVec,Fin.sum_univ_succ]
  ring

/-- Polar identity for every free vector in the original ambient space. -/
theorem freePolar {F : Poly k n} {G : Poly k 4} (cubic : G.IsHomogeneous 3)
    (L : Vec k n →ₗ[k] Vec k 5 × Vec k 4)
    (form : ∀ y,eval y F=dot (L y).1 (ternarySquareCentreMap (Fin.tail (L y).2))+eval (L y).2 G)
    {v : Vec k n} (free : (L v).2=0) (y : Vec k n) :
    eval y (polar F v)=dot (L v).1 (ternarySquareCentreMap (Fin.tail (L y).2)) := by
  let M := fiveSingleLineNormal G cubic
  have values (x) : eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual := by
    rw [fiveSingleLineNormal_value];exact form x
  rw [normalModel_freePolar M L values v free,eval_linearPullback,←fiveSingleLineNormal_value G cubic]
  change eval (L y).2 (∑ i,(L v).1 i • M.outputs i)=dot (L v).1 (M.mapValue (L y).2)
  simp [dot,NormalForms.mapValue,smul_eq_C_mul]

theorem freeHessianKernel {F : Poly k n} (hom : F.IsHomogeneous 3) {G : Poly k 4} (cubic : G.IsHomogeneous 3)
    (L : Vec k n →ₗ[k] Vec k 5 × Vec k 4)
    (form : ∀ y,eval y F=dot (L y).1 (ternarySquareCentreMap (Fin.tail (L y).2))+eval (L y).2 G)
    {u : Vec k n} (free : (L u).2=0) (p : Vec k n)
    (zero : freeGradient (Fin.tail (L p).2) (L u).1=0) : u∈(hessian F p).mulVecLin.ker := by
  change hessian F p*ᵥu=0
  rw [cubicHessian_mul_swap hom,←cubicHessianMap_apply hom]
  apply dotProduct_eq_zero _ fun y ↦ ?_
  have inc := quadric_normalIncrement (cubicPolar_homogeneous hom u) y p
  simp only [freePolar cubic L form free] at inc
  have eq := coefficient_increment (L u).1 (Fin.tail (L y).2) (Fin.tail (L p).2)
  rw [zero,zero_dotProduct,add_zero] at eq
  have plus : Fin.tail (L (y+p)).2=Fin.tail (L y).2+Fin.tail (L p).2 := by rw [map_add];rfl
  rw [plus,eq] at inc
  change (quadricHessian k n (polar F u)*ᵥp) ⬝ᵥ y=0
  linear_combination -inc

/-- In every standard presentation each rank-seven Hessian has kernel
contained in the four-normal kernel. Larger ranks are impossible. -/
theorem highKernel_le_free {F : Poly k n} (hom : F.IsHomogeneous 3) {G : Poly k 4} (cubic : G.IsHomogeneous 3)
    (L : Vec k n →ₗ[k] Vec k 5 × Vec k 4) (sur : Function.Surjective L)
    (form : ∀ y,eval y F=dot (L y).1 (ternarySquareCentreMap (Fin.tail (L y).2))+eval (L y).2 G)
    (p : Vec k n) (high : 7≤(hessian F p).rank) :
    (hessian F p).rank=7 ∧ ∀ v∈(hessian F p).mulVecLin.ker,(L v).2=0 := by
  let N := (LinearMap.snd k (Vec k 5) (Vec k 4)).comp L
  let A := (LinearMap.fst k (Vec k 5) (Vec k 4)).comp L
  let S := N.ker
  let C := (freeGradient (Fin.tail (L p).2)).comp (A.comp S.subtype)
  let U := C.ker.map S.subtype
  let D := (hessian F p).mulVecLin.ker
  have sub : U≤D := by
    rintro _ ⟨v,h,rfl⟩
    exact freeHessianKernel hom cubic L form v.property p h
  have onto : Function.Surjective N := fun z ↦ (sur (0,z)).imp fun _ h ↦ congrArg Prod.snd h
  have dS := N.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dS
  change 4+finrank k S=n at dS
  have dC := C.finrank_range_add_finrank_ker
  have du : finrank k U=finrank k C.ker := Submodule.finrank_map_subtype_eq _ _
  have cap : finrank k C.range≤3 := (Submodule.finrank_le C.range).trans_eq (finrank_fin_fun k)
  have dim := (hessian F p).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at dim
  change (hessian F p).rank+finrank k D=n at dim
  have inc : finrank k U≤finrank k D := Submodule.finrank_mono sub
  have eq : U=D := Submodule.eq_of_le_of_finrank_eq sub (show finrank k U=finrank k D by omega)
  refine ⟨by omega,fun v hv ↦ ?_⟩
  obtain ⟨u,_,rfl⟩ : v∈U := eq.symm ▸ hv
  exact u.property

end DimensionGrowth.FiveSingleLine
