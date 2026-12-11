/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseResidueRadical
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicBoundaryQuadraticPair

/-! Exact ground rank of the residual quadratic on the essential
boundary vertex. Its restricted radical injects into the ambient dual. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Ground data for the binary and ternary branches. On the common
kernel the rank of D is 6−2m, its restricted radical has dimension
m+1, and it contains no nonzero direction in the ambient radical. -/
theorem planeBase_residueQuadraticRank {k : Type} [Field k] [Fintype k] (F : Poly k 8)
    (char : 3<ringChar k) (hom : F.IsHomogeneous 3) (cod : singularCodim F 3)
    (shape : geomNormal F 4 4 fun M ↦ containsPlane M.base) :
    ∃ (m : ℕ) (C : Poly k m) (Y : Module.Dual k (Vec k 8)) (Z : Vec k 8 →ₗ[k] Vec k m)
      (D : Poly k 8), let U := (Y.prod Z).ker
      let B := quadricHessian k 8 D
      let R := restrictedMatrixRadical B U
      (m=2 ∨ m=3) ∧ C.IsHomogeneous 3 ∧ Squarefree (geometric C) ∧ effective C=m ∧
      D.IsHomogeneous 2 ∧ F=linearPullback Z C+functionalPolynomial Y*D ∧
      Function.Surjective (Y.prod Z) ∧ finrank k U+m+1=8 ∧ finrank k R=m+1 ∧
      finrank k U-finrank k R=6-2*m ∧ U⊓B.mulVecLin.ker=⊥ ∧
      (∀ x,x∈baseSpace Y.ker ↔ (hessian (geometric F) x).rank≤5) ∧
      (∀ x,x∉baseSpace Y.ker → (hessian (geometric F) x).rank=8) := by
  obtain ⟨m,C,Y,Z,D,branch,hC,red,eff,hD,eq,sur,dim,marked,off⟩ := planeBase_residueQuadraticPresentation F char hom cod shape
  obtain ⟨p,read⟩ := sur (1,0)
  have yp : Y p=1 := congrArg Prod.fst read
  have live := yp.trans_ne one_ne_zero
  obtain ⟨full,rad⟩ := planeBase_residueBoundaryRadical char hom shape C hC eff Y Z sur D eq marked off p live
  rw [cubicBoundary_restrictedRadical C Y Z hD eq p live] at rad
  let B := quadricHessian k 8 D
  let U := (Y.prod Z).ker
  let R := restrictedMatrixRadical B U
  change finrank k R=m+1 at rad
  change finrank k U+m+1=8 at dim
  have trans : U⊓B.mulVecLin.ker=⊥ := by
    apply le_antisymm _ bot_le
    rintro v ⟨hv,zero⟩
    have yv : Y v=0 := congrArg Prod.fst (show (Y.prod Z) v=0 from hv)
    have zv : Z v=0 := congrArg Prod.snd (show (Y.prod Z) v=0 from hv)
    have dead : (hessian F p) *ᵥ v=0 := by
      apply dotProduct_eq_zero
      intro w
      rw [dotProduct_comm,cubicBoundary_quadraticPair C Y Z hD eq p v w yv zv,show (quadricHessian k 8 D) *ᵥ v=0 from zero]
      simp
    have rk := (hessian F p).mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,full,finrank_fin_fun] at rk
    have bot : (hessian F p).mulVecLin.ker=⊥ := Submodule.finrank_eq_zero.mp (by omega)
    exact bot ▸ (show v∈(hessian F p).mulVecLin.ker from dead)
  exact ⟨m,C,Y,Z,D,branch,hC,red,eff,hD,eq,sur,dim,rad,by change finrank k U-finrank k R=6-2*m;omega,trans,marked,off⟩

end DimensionGrowth
