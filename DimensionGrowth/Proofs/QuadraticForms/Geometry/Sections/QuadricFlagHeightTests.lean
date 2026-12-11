/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.CommonTransverseRadicals
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.QuotientBoxIntersection
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Combinatorics.Nullstellensatz

/-! Polynomial tests for the normal and its spanning plane. A frame
can have infinitely many choices even when its normalized normal is unique. -/

@[expose] public noncomputable section
open scoped Classical
open Module Matrix MvPolynomial
namespace DimensionGrowth

section
variable {k : Type} [Field k] {n s : ℕ}

/-- Lower rank tests on matrices can use minors in the original rows and columns. -/
theorem flagFrame_rank_iff_minor (M : Matrix (Fin n) (Fin s) k) (r : ℕ) :
    r ≤ M.rank ↔ ∃ (p : Fin r ↪ Fin n) (q : Fin r ↪ Fin s), (M.submatrix p q).det ≠ 0 := by
  constructor
  · intro rank
    obtain ⟨κ,c,hc,span,ind⟩ := exists_linearIndependent' k M.col
    let : Finite κ := Finite.of_injective c hc
    let : Fintype κ := Fintype.ofFinite κ
    have card : Fintype.card κ = M.rank := by
      rw [linearIndependent_iff_card_eq_finrank_span.mp ind,Set.finrank,span,finrank_span_range_col]
    let e := (Fin.castLEEmb (card ▸ rank)).trans (Fintype.equivFin κ).symm.toEmbedding
    let q := e.trans ⟨c,hc⟩
    obtain ⟨p,minor⟩ := exists_row_minor (M.submatrix id q) (ind.comp e e.injective)
    exact ⟨p,q,minor⟩
  · rintro ⟨p,q,minor⟩
    have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr minor)
    have eq : (M.submatrix p q).rank = r := by simpa using Matrix.rank_of_isUnit _ unit
    exact eq ▸ M.rank_submatrix_le p q

/-- The rank of the Gram matrix in independent frame columns keeps the
whole radical of the restriction, also for degenerate ambient matrices. -/
theorem flagFrame_gramRank (M : Matrix (Fin n) (Fin s) k) (Q : Mat k n)
    (inj : Function.Injective M.mulVecLin) :
    finrank k (restrictedMatrixRadical Q M.mulVecLin.range) + (Mᵀ * Q * M).rank = s := by
  let U := M.mulVecLin.range
  let A := restrictedMatrixRadical Q U
  let G := Mᵀ * Q * M
  have orth : coordinateAnnihilator U = Mᵀ.mulVecLin.ker := by
    rw [show U = _ from M.range_mulVecLin]
    exact coordinateAnnihilator_frame Mᵀ
  have ker : G.mulVecLin.ker = A.comap M.mulVecLin := by
    ext x
    change G *ᵥ x = 0 ↔ M *ᵥ x ∈ restrictedMatrixRadical Q U
    rw [restrictedMatrixRadical,Submodule.mem_inf,Submodule.mem_comap,orth,LinearMap.mem_ker,
      Matrix.mulVecLin_apply,Matrix.mulVecLin_apply]
    simp only [G,Matrix.mulVec_mulVec,Matrix.mul_assoc]
    exact ⟨fun h ↦ ⟨⟨x,rfl⟩,h⟩,And.right⟩
  have image : G.mulVecLin.ker.map M.mulVecLin = A := by
    rw [ker,Submodule.map_comap_eq_self (show A ≤ M.mulVecLin.range from inf_le_left)]
  have kr := (Submodule.equivMapOfInjective M.mulVecLin inj G.mulVecLin.ker).finrank_eq
  rw [image] at kr
  have rk := G.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun] at rk
  change finrank k A + G.rank = s
  rw [← kr,add_comm]
  exact rk

def flagFrameQuadric {R : Type} [CommRing R] (Q : Matrix (Fin n) (Fin n) R) : Poly R n :=
  ∑ i, X i * ∑ j, MvPolynomial.C (Q i j) * X j

theorem flagFrameQuadric_eval (Q : Mat k n) (x : Vec k n) :
    eval x (flagFrameQuadric Q) = quad Q x := by
  simp [flagFrameQuadric,quad,dot,Matrix.mulVec,dotProduct]

theorem flagFrameQuadric_degree (Q : Mat k n) : (flagFrameQuadric Q).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul ..).trans
  have bound : (∑ j, C (Q i j) * X j).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul ..).trans (by simp)
  simpa using Nat.add_le_add (totalDegree_X (R:=k) i).le bound

/-- The three grid values also detect a nonzero quadratic after reduction
in odd characteristic. -/
private theorem flagGrid_nonzero [NeZero (2:k)] {m : ℕ} (F : Poly k m)
    (nz : F ≠ 0) (hd : F.totalDegree ≤ 2) :
    ∃ g : Fin m → Fin 3, eval (quadraticGridPoint g) F ≠ 0 := by
  classical
  let points := Finset.univ.image (fun j : Fin 3 ↦ (j.val : k))
  have twoOne : (2:k) ≠ 1 := by
    intro h
    apply one_ne_zero (α:=k)
    linear_combination h
  have inj : Function.Injective (fun j : Fin 3 ↦ (j.val : k)) := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [NeZero.ne (2:k), (NeZero.ne (2:k)).symm,twoOne,twoOne.symm] at eq
  have size : points.card=3 := by simp [points,Finset.card_image_of_injective _ inj]
  by_contra! zero
  apply nz
  refine eq_zero_of_eval_zero_at_prod_finset F (fun _ ↦ points)
    (fun i ↦ size ▸ Nat.lt_succ_of_le ((F.degreeOf_le_totalDegree i).trans hd)) ?_
  intro x hx
  choose g _ eq using fun i ↦ Finset.mem_image.mp (hx i)
  exact (funext eq : quadraticGridPoint g=x) ▸ zero g

/-- Equality of the cubic gradient with a specified rank-one output can
be tested on three integer values per frame coordinate. -/
theorem flagFrame_gradientGrid [NeZero (2:k)] (F : Poly k n) (hom : F.IsHomogeneous 3)
    (M : Matrix (Fin n) (Fin s) k) (y : Vec k n) (Q : Mat k n) :
    (∀ g : Fin s → Fin 3, ∀ i, let x := M *ᵥ quadraticGridPoint g
      eval x (pderiv i F) = quad Q x * y i) ↔
    ∀ x ∈ M.mulVecLin.range, ∀ i, eval x (pderiv i F) = quad Q x * y i := by
  constructor
  · intro grid x hx i
    obtain ⟨a,rfl⟩ := hx
    let test := pderiv i F - flagFrameQuadric Q * C (y i)
    have degree : test.totalDegree ≤ 2 := (totalDegree_sub ..).trans (max_le
      (show (pderiv i F).IsHomogeneous 2 from hom.pderiv).totalDegree_le
      ((totalDegree_mul ..).trans (by simpa using flagFrameQuadric_degree Q)))
    have zero : linearPullback M.mulVecLin test = 0 := by
      by_contra ne
      obtain ⟨g,nz⟩ := flagGrid_nonzero _ ne ((linearPullback_totalDegree_le ..).trans degree)
      apply nz
      rw [eval_linearPullback]
      simp only [test,map_sub,map_mul,eval_C,flagFrameQuadric_eval,sub_eq_zero]
      exact grid g i
    have value := congrArg (eval a) zero
    simpa only [eval_linearPullback,test,map_sub,map_mul,eval_C,flagFrameQuadric_eval,map_zero,sub_eq_zero] using value
  · exact fun source g i ↦ source _ ⟨_,rfl⟩ i

/-- The actual conditions on the field entries of an incidence witness. -/
def flagFrameTests (F : Poly k n) (M : Matrix (Fin n) (Fin s) k) (Q : Mat k n) (y : Vec k n)
    (j : Fin n) : Prop :=
  y j = 1 ∧ Q.IsSymm ∧ (∀ t, dot y (M.col t) = 0) ∧
    ∀ g : Fin s → Fin 3, ∀ i, let x := M *ᵥ quadraticGridPoint g
      eval x (pderiv i F) = quad Q x * y i

/-- Every frame satisfying the displayed polynomial tests yields a flag,
with the tested hyperplane as its actual kernel. -/
theorem flagFrame_to_normalFlag [NeZero (2:k)] (F : Poly k n) (hom : F.IsHomogeneous 3)
    (M : Matrix (Fin n) (Fin s) k) (Q : Mat k n) (y : Vec k n) {j : Fin n}
    (tests : flagFrameTests F M Q y j) (full : s ≤ M.rank) :
    let S := M.mulVecLin.range
    let A := restrictedMatrixRadical Q S
    let H := (dotProductEquiv k (Fin n) y).ker
    finrank k S = s ∧ normalFlag F A S H (Mᵀ * Q * M).rank := by
  obtain ⟨unit,sym,rows,grid⟩ := tests
  have size : M.rank = s := (M.rank_le_card_width.trans_eq (Fintype.card_fin _)).antisymm full
  have dim : finrank k M.mulVecLin.range = s := M.finrank_range_mulVecLin.trans size
  have rk := M.mulVecLin.finrank_range_add_finrank_ker
  rw [dim,finrank_fin_fun] at rk
  have inj := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (show finrank k M.mulVecLin.ker=0 by omega))
  have nz : y ≠ 0 := fun h ↦ zero_ne_one ((congrFun h j).symm.trans unit)
  refine ⟨dim,inf_le_left,?_,?_,y,Q,nz,sym,rfl,(flagFrame_gradientGrid F hom M y Q).mp grid,
    Set.ext (fun x ↦ mem_restrictedMatrixRadical Q _ x),(flagFrame_gramRank M Q inj).trans dim.symm⟩
  · rw [M.range_mulVecLin]
    exact Submodule.span_le.mpr fun _ ⟨i,h⟩ ↦ h ▸ rows i
  · have nonzero := (dotProductEquiv k (Fin n)).map_ne_zero_iff.mpr nz
    simpa using (dotProductEquiv k (Fin n) y).finrank_ker_add_one_of_ne_zero nonzero

/-- Two normals on the same affine projective chart agree coordinatewise
if their kernels coincide. -/
theorem normalizedFlagNormal_unique {u v : Vec k n} {i : Fin n} (a : u i=1) (b : v i=1)
    (same : (dotProductEquiv k (Fin n) u).ker = (dotProductEquiv k (Fin n) v).ker) : u=v := by
  funext j
  let x : Vec k n := Pi.single j 1 - u j • Pi.single i 1
  have test (w : Vec k n) : (dotProductEquiv k (Fin n) w) x = w j - u j * w i := by
    change w ⬝ᵥ (Pi.single j 1-u j • Pi.single i 1) = _
    simp [dotProduct_sub,dotProduct_smul]
  have xu : x ∈ (dotProductEquiv k (Fin n) u).ker := by rw [LinearMap.mem_ker,test,a]; ring
  have xv := LinearMap.mem_ker.mp (same ▸ xu : x ∈ (dotProductEquiv k (Fin n) v).ker)
  rw [test,b,mul_one,sub_eq_zero] at xv
  exact xv.symm

end
end DimensionGrowth
