/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientScrollPresentations
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.AmbientSplitQuadricPreservers
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSpaceNormalModel
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! The first two columns of a scroll presentation, as a linear map
from the original space. Two such presentations of the same rank-four
quadric differ by row and column changes and possibly a transpose. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
namespace ScrollMinorPresentation

variable {k : Type} [Field k] {n : ℕ} {J I : Ideal (Poly k n)} {Q : Poly k n}

def entry (M : ScrollMinorPresentation J Q) (i : Fin 2) (j : Fin 3) : Poly k n :=
  if i=0 then M.topRow j else M.bottomRow j

theorem entry_hom (M : ScrollMinorPresentation J Q) (i j) : (M.entry i j).IsHomogeneous 1 := by
  unfold entry
  split_ifs <;> first | apply M.top_hom | apply M.bottom_hom

/-- The original six homogeneous linear entries as functionals. -/
def entryForm (M : ScrollMinorPresentation J Q) (i : Fin 2) (j : Fin 3) : Dual k (Vec k n) :=
  dotProductEquiv k (Fin n) (Classical.choose (homogeneous_one (M.entry_hom i j)))

theorem entryForm_apply (M : ScrollMinorPresentation J Q) (i j) (x : Vec k n) :
    M.entryForm i j x=eval x (M.entry i j) := by
  rw [Classical.choose_spec (homogeneous_one (M.entry_hom i j))]
  simp [entryForm,linForm,dotProduct]

/-- The distinguished binary block, still in the original ambient coordinates. -/
def blockMap (M : ScrollMinorPresentation J Q) : Vec k n →ₗ[k] Mat k 2 where
  toFun x := Matrix.of fun i j ↦ M.entryForm i j.castSucc x
  map_add' x y := by ext i j; exact (M.entryForm i j.castSucc).map_add x y
  map_smul' a x := by ext i j; exact (M.entryForm i j.castSucc).map_smul a x

theorem blockMap_apply (M : ScrollMinorPresentation J Q) (x : Vec k n) (i j) :
    M.blockMap x i j=eval x (M.entry i j.castSucc) := M.entryForm_apply i j.castSucc x

theorem blockMap_det (M : ScrollMinorPresentation J Q) (x : Vec k n) :
    (M.blockMap x).det=eval x Q := by
  apply Eq.trans _ (congrArg (eval x) M.firstMinor.symm)
  simp [Matrix.det_fin_two,blockMap_apply,entry]

/-- The effective rank forces every matrix to occur if the common
quadric has rank four. This keeps all radical coordinates in the source. -/
theorem blockMap_surjective [CharZero k] (M : ScrollMinorPresentation J Q) (rank : effective Q=4) :
    Function.Surjective M.blockMap := by
  let L := M.blockMap
  have dim : effective Q≤finrank k L.range :=
    effective_le_presentation (g:=fun X : L.range ↦ X.val.det)
      ⟨L.rangeRestrict,L.surjective_rangeRestrict,fun x ↦ (M.blockMap_det x).symm⟩
  have size : finrank k (Mat k 2)=4 := by simp [Mat,Module.finrank_matrix]
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  exact (Submodule.finrank_le L.range).antisymm (size ▸ rank ▸ dim)

/-- Make the four block entries the last four coordinates of an
invertible frame. The remaining coordinates range over its full kernel. -/
theorem rankFour_frame [CharZero k] (M : ScrollMinorPresentation J Q) (rank : effective Q=4) :
    ∃ (r : ℕ) (E : Vec k (r+4) ≃ₗ[k] Vec k n), ∀ (x : Vec k r) (a b c d : k),
      M.blockMap (E (Fin.append x ![a,b,c,d]))=!![a,b;c,d] := by
  let row : Mat k 2 →ₗ[k] Vec k 4 := {
    toFun A := ![A 0 0,A 0 1,A 1 0,A 1 1]
    map_add' A B := by ext i; fin_cases i <;> rfl
    map_smul' c A := by ext i; fin_cases i <;> rfl }
  let L := row.comp M.blockMap
  have onto : Function.Surjective L := by
    intro y
    obtain ⟨x,eq⟩ := M.blockMap_surjective rank !![y 0,y 1;y 2,y 3]
    refine ⟨x,?_⟩
    change row (M.blockMap x)=y
    rw [eq]
    funext i
    fin_cases i <;> rfl
  obtain ⟨E,coord⟩ := surjection_fibreCoordinates L onto
  refine ⟨_,E,fun x a b c d ↦ ?_⟩
  let y := Fin.append x ![a,b,c,d]
  have values (i : Fin 4) : row (M.blockMap (E y)) i=(![a,b,c,d] : Vec k 4) i :=
    (congrFun (coord y) i).trans (Fin.append_right ..)
  ext i j
  fin_cases i <;> fin_cases j <;> first | exact values 0 | exact values 1 | exact values 2 | exact values 3

end ScrollMinorPresentation
namespace SplitQuadric

variable {k : Type} [Field k]

private theorem det_translate_separates (M N : Mat k 2) (values : ∀ Z : Mat k 2,(Z+M).det=(Z+N).det) : M=N := by
  have base := values 0
  simp only [zero_add,Matrix.det_fin_two] at base
  ext i j
  fin_cases i <;> fin_cases j
  · change M 0 0=N 0 0
    have h := values (Matrix.single 1 1 1)
    simp [Matrix.det_fin_two,Matrix.single] at h
    linear_combination h-base
  · change M 0 1=N 0 1
    have h := values (Matrix.single 1 0 1)
    simp [Matrix.det_fin_two,Matrix.single] at h
    linear_combination base-h
  · change M 1 0=N 1 0
    have h := values (Matrix.single 0 1 1)
    simp [Matrix.det_fin_two,Matrix.single] at h
    linear_combination base-h
  · change M 1 1=N 1 1
    have h := values (Matrix.single 0 0 1)
    simp [Matrix.det_fin_two,Matrix.single] at h
    linear_combination h-base

/-- Two surjective linear frames with the same determinant factor
through the same quotient of their common source. They differ by
invertible changes of rows and columns, possibly after transposition. -/
theorem equalDeterminantFrames {W : Type*} [AddCommGroup W] [Module k W]
    (L R : W →ₗ[k] Mat k 2) (left : Function.Surjective L) (right : Function.Surjective R)
    (values : ∀ x,(L x).det=(R x).det) : ∃ (swap : Bool) (U V : Mat k 2), IsUnit U ∧ IsUnit V ∧
      ∀ x,R x=U*(if swap then (L x)ᵀ else L x)*V := by
  obtain ⟨g,inv⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr left)
  let T := R.comp g
  have section_ (A : Mat k 2) : L (g A)=A := LinearMap.congr_fun inv A
  have det (A : Mat k 2) : (T A).det=A.det := (values _).symm.trans (congrArg Matrix.det (section_ A))
  obtain ⟨swap,U,V,unitU,unitV,pres⟩ := determinantPreserver T det
  refine ⟨swap,U,V,unitU,unitV,fun x ↦ (det_translate_separates _ (T (L x)) ?_).trans (pres _)⟩
  intro Z
  obtain ⟨y,rfl⟩ := right Z
  change (R y+R x).det=(R y+R (g (L x))).det
  rw [←R.map_add,←R.map_add,←values,←values,L.map_add,L.map_add,section_]

end SplitQuadric
namespace ScrollMinorPresentation

variable {k : Type} [Field k] {n : ℕ} {J I : Ideal (Poly k n)} {Q : Poly k n}

/-- Classification on the actual first two columns of two scrolls
cut out by the same rank-four quadric. -/
theorem rankFour_blocks [CharZero k] (M : ScrollMinorPresentation J Q) (N : ScrollMinorPresentation I Q)
    (rank : effective Q=4) : ∃ (swap : Bool) (U V : Mat k 2), IsUnit U ∧ IsUnit V ∧
      ∀ x,N.blockMap x=U*(if swap then (M.blockMap x)ᵀ else M.blockMap x)*V :=
  SplitQuadric.equalDeterminantFrames M.blockMap N.blockMap (M.blockMap_surjective rank) (N.blockMap_surjective rank)
    (fun x ↦ (M.blockMap_det x).trans (N.blockMap_det x).symm)

end ScrollMinorPresentation
end DimensionGrowth
