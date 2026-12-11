/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicRankTwoRadical
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicFreePolarHeight
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ConicPolarCofactorHeight

/-! In a double-line presentation with minimal section vertex, the
restricted rank-one polars cut out a rational space of codimension two.
Its Plücker height can be bounded together with the true cubic vertex. -/
public noncomputable section
open Module Matrix MvPolynomial Height
namespace DimensionGrowth

/-- A genuine double-line family determines the original codimension-two
polar radical in the very same standard frame as its rank-one quadratic. -/
theorem planeConicFive_doubleLine_minimalRadical {K : Type} [Field K] [CharZero K] {n : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous 3)
    (shape : geomNormal F 4 5 fun M ↦ M.vanishesOnPlaneConic 1)
    (noTwo : ¬geomNormal F 4 5 fun M ↦ M.vanishesOnPlaneConic 2)
    (minimal : finrank K (sectionVertexSpace F (planeConicHessianHyperplane F))+5=n) :
    ∃ (A : Mat (Alg K) 3) (G : Poly (Alg K) 4)
      (L : Vec (Alg K) n →ₗ[Alg K] Vec (Alg K) 5 × Vec (Alg K) 4) (W : Submodule K (Vec K n)),
      A.IsSymm ∧ A.rank=1 ∧ G.IsHomogeneous 3 ∧ Function.Surjective L ∧
      (∀ x,eval x (geometric F)=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G) ∧
      PlaneConicPolarRadicalFlag F W 1 ∧
      ∀ y,y∈baseSpace W ↔ (L y).2 0=0 ∧ A*ᵥFin.tail (L y).2=0 := by
  obtain ⟨M,model,J,A,inj,sym,lb,plane⟩ := shape
  have rank : A.rank=1 := by
    by_contra ne
    exact noTwo ⟨M,model,J,A,inj,sym,by omega,plane⟩
  obtain ⟨e,T,_,change⟩ := planeConicFive_markedCoordinates M J A inj plane
  let G := linearPullback e.toLinearMap M.residual
  have cubic : G.IsHomogeneous 3 := homogeneous_linearPullback _ M.cubic
  obtain ⟨L,sur,form⟩ := planeConicFive_framePresentation _ M model A e T change
  obtain ⟨du,dh,free,normal,cut⟩ := planeConicFive_minimal_markedFrame F hom
    (r:=1) ⟨M,model,J,A,inj,sym,lb,plane⟩ A sym G cubic L sur form minimal
  obtain ⟨W,flag,member⟩ := planeConicFive_polarRadicalFrame F hom A sym G cubic L sur form minimal du dh free normal cut
  exact ⟨A,G,L,W,sym,rank,cubic,sur,form,rank ▸ flag,member⟩

/-- The original rank-one cofactor inequality removes the two auxiliary
heights of the section vertex and of the normal kernel. -/
theorem planeConicFive_doubleLine_vertexRadicalHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ),∀ (F : Poly K n) (r : ℕ) (W : Submodule K (Vec K n)), F.IsHomogeneous 3 →
      (geomNormal F 4 5 fun M ↦ M.vanishesOnPlaneConic r) →
      finrank K (sectionVertexSpace F (planeConicHessianHyperplane F))+5=n →
      PlaneConicPolarRadicalFlag F W 1 →
      planeHeight (kernelSpace F)*planeHeight (planeConicHessianHyperplane F)^2*planeHeight W^2≤C*coeffHeight F^5 := by
  obtain ⟨a,ha,vertex⟩ := planeConicFive_minimalFreePolarHeight K n
  obtain ⟨b,hb,polar⟩ := conicPolar_sectionRadicalHeight K n 1 (by decide)
  refine ⟨a*b,one_le_mul_of_one_le_of_one_le ha hb,?_⟩
  intro F r W hom shape minimal flag
  let H := planeConicHessianHyperplane F
  let U := planeConicNormalKernel F
  let E := sectionVertexSpace F H
  obtain ⟨_,_,_,_,_,_,_,_,inside,_,du,dh,_,_,_,_⟩ := planeConicFive_minimalKernelFrame F hom shape minimal
  change E≤U at inside
  change finrank K U+4=n at du
  change finrank K H+1=n at dh
  change finrank K E+5=n at minimal
  have dw := flag.codimension
  have first := vertex F r hom shape minimal
  have second := polar F H U W hom dh du inside (show finrank K E+1=finrank K U by omega)
    (show finrank K W+1=finrank K H by omega) flag.radical
  simp only [pow_one] at second
  change planeHeight W^2*planeHeight E≤b*coeffHeight F*planeHeight H^2*planeHeight U at second
  change planeHeight (kernelSpace F)*planeHeight H^4*planeHeight U≤a*coeffHeight F^4*planeHeight E at first
  change planeHeight (kernelSpace F)*planeHeight H^2*planeHeight W^2≤_
  apply (mul_le_mul_iff_left₀ (mul_pos (sq_pos_of_pos (mulHeight_pos _ : 0<planeHeight H)) (mulHeight_pos _ : 0<planeHeight U))).mp
  change planeHeight (kernelSpace F)*planeHeight H^2*planeHeight W^2*(planeHeight H^2*planeHeight U) ≤
    a*b*coeffHeight F^5*(planeHeight H^2*planeHeight U)
  calc
    _ = (planeHeight (kernelSpace F)*planeHeight H^4*planeHeight U)*planeHeight W^2 := by ring
    _ ≤ (a*coeffHeight F^4*planeHeight E)*planeHeight W^2 := mul_le_mul_of_nonneg_right first (sq_nonneg _)
    _ = a*coeffHeight F^4*(planeHeight W^2*planeHeight E) := by ring
    _ ≤ a*coeffHeight F^4*(b*coeffHeight F*planeHeight H^2*planeHeight U) :=
      mul_le_mul_of_nonneg_left second (mul_nonneg (zero_le_one.trans ha) (pow_nonneg (mulHeight_pos _).le _))
    _ = _ := by ring

end DimensionGrowth
