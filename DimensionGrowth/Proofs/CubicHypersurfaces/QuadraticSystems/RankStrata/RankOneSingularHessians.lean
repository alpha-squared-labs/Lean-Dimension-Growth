/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSingularSpaces
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The singular points with Hessian rank at most one on a cubic
sevenfold with small singular locus. Their linear span is singular.
If that span has vector dimension four, some quadratic Hessian minor
cuts it properly. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def twoRowMinorsZero (A : Mat k n) : Prop :=
  ∀ i h j l, A i j * A h l = A i l * A h j

theorem twoRowMinorsZero_of_rank {A : Mat k n} (rank : A.rank ≤ 1) : twoRowMinorsZero A := by
  intro i h j l
  let T := A.submatrix ![i,h] ![j,l]
  have det : T.det = 0 := by
    by_contra nz
    have cap := (A.rank_submatrix_le ![i,h] ![j,l]).trans rank
    change T.rank ≤ 1 at cap
    rw [rank_of_det_ne_zero nz,Fintype.card_fin] at cap
    omega
  rw [det_fin_two] at det
  exact sub_eq_zero.mp det

/-- If every two-row minor vanishes, (Av)ᵢ² equals Aᵢᵢ times the
quadratic value. In particular every isotropic vector is radical. -/
theorem symmetricMinors_isotropic {A : Mat k n} (sym : A.IsSymm) (low : twoRowMinorsZero A)
    (v : Vec k n) (iso : v ⬝ᵥ A *ᵥ v = 0) : A *ᵥ v = 0 := by
  funext i
  have eq : ((A *ᵥ v) i)^2 = A i i * (v ⬝ᵥ A *ᵥ v) := by
    simp only [sq,mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    have minor := low i j i l
    rw [sym.apply i j] at minor
    linear_combination -(v j*v l)*minor
  rw [iso,mul_zero] at eq
  exact (mul_self_eq_zero.mp (by simpa only [sq] using eq))

private theorem row_zero_of_diagonal {A : Mat k n} (sym : A.IsSymm) (low : twoRowMinorsZero A)
    {i : Fin n} (zero : A i i = 0) (j : Fin n) : A i j = 0 := by
  have minor := low i j i j
  rw [zero,zero_mul,sym.apply i j] at minor
  exact (mul_self_eq_zero.mp minor.symm)

private theorem zero_increment {A B : Mat k n} (sym : B.IsSymm) (loA : twoRowMinorsZero A)
    (loB : twoRowMinorsZero B) (sum : twoRowMinorsZero (A+B)) {i : Fin n}
    (pivot : A i i ≠ 0) (zero : B i i = 0) : B = 0 := by
  ext h j
  have row := row_zero_of_diagonal sym loB zero
  have col (u) : B u i = 0 := (sym.apply i u).trans (row u)
  have pair := sum i h i j
  simp only [Matrix.add_apply,zero,row,col,add_zero] at pair
  exact add_eq_left.mp (mul_left_cancel₀ pivot (pair.trans (loA i h i j).symm))

/-- A symmetric matrix family whose restriction to W has at least two
independent active directions contains a matrix of rank at least two.
The displayed numerical condition allows a kernel of arbitrary dimension. -/
theorem symmetricFamily_nonzeroMinor_of_dimension (H : Vec k n →ₗ[k] Mat k n) (sym : ∀ x, (H x).IsSymm)
    (W : Submodule k (Vec k n)) (size : finrank k (LinearMap.ker H) + 2 ≤ finrank k W) :
    ∃ x ∈ W, ¬twoRowMinorsZero (H x) := by
  by_contra! all
  obtain ⟨u,hu,ne⟩ : ∃ u ∈ W, H u ≠ 0 := by
    by_contra! zeros
    have : finrank k W ≤ finrank k H.ker := Submodule.finrank_mono (show W ≤ H.ker from fun u hu ↦ zeros u hu)
    omega
  obtain ⟨i,pivot⟩ : ∃ i, H u i i ≠ 0 := by
    by_contra! diag
    exact ne (Matrix.ext fun i j ↦ row_zero_of_diagonal (sym u) (all u hu) (diag i) j)
  let f : W →ₗ[k] k := ((LinearMap.proj i).comp ((LinearMap.proj i).comp H)).comp W.subtype
  have sub : (LinearMap.ker f).map W.subtype ≤ LinearMap.ker H := by
    rintro y ⟨w,hw,rfl⟩
    have sum := all (u+w.val) (W.add_mem hu w.property)
    rw [map_add] at sum
    exact zero_increment (sym _) (all _ hu) (all _ w.property) sum pivot (show f w = 0 from hw)
  have ker := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq] at ker
  have range := Submodule.finrank_le (LinearMap.range f)
  rw [finrank_self] at range
  have := f.finrank_range_add_finrank_ker
  omega

/-- In nine variables the small singular-Hessian locus uses the case
where the vertex has dimension at most one. -/
theorem symmetricFamily_nonzeroMinor (H : Vec k n →ₗ[k] Mat k n) (sym : ∀ x, (H x).IsSymm)
    (vertex : finrank k (LinearMap.ker H) ≤ 1) (W : Submodule k (Vec k n)) (size : 3 ≤ finrank k W) :
    ∃ x ∈ W, ¬twoRowMinorsZero (H x) :=
  symmetricFamily_nonzeroMinor_of_dimension H sym W (by omega)

def singularLowHessian (F : Poly k n) : Set (Vec k n) :=
  {p ∈ singularCone F | twoRowMinorsZero (hessian F p)}

theorem singularLowHessian_span [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3) :
    (Submodule.span k (singularLowHessian F) : Set (Vec k n)) ⊆ singularCone F := by
  let W := Submodule.span k (singularLowHessian F)
  have annihilate (p) (hp : p ∈ singularLowHessian F) : W ≤ LinearMap.ker (hessian F p).mulVecLin := by
    apply Submodule.span_le.mpr
    intro v hv
    apply symmetricMinors_isotropic (hessian_isSymm F _) hp.2
    rw [cubicHessian_mul_swap hom,(hessian_isSymm F v).dotProduct_mulVec_comm,
      (cubicHessian_self_zero_iff hom _).mpr hv.1,dotProduct_zero]
  intro x hx
  have sub : W ≤ LinearMap.ker (hessian F x).mulVecLin := by
    apply Submodule.span_le.mpr
    intro p hp
    change (hessian F x) *ᵥ p = 0
    rw [cubicHessian_mul_swap hom]; exact annihilate _ hp hx
  exact (cubicHessian_self_zero_iff hom x).mp (sub hx)

/-- A proper minor cuts the span in the borderline dimension, provided
the vertex has dimension strictly less than the desired bound. -/
theorem singularLowHessian_dimension [IsAlgClosed k] [CharZero k] {F : Poly k n} {b : ℕ}
    (hom : F.IsHomogeneous 3) (vertexDim : n-effective F < b)
    (small : affineDim (singularCone F) ≤ ↑(b+1)) :
    dimAtMost (singularLowHessian F) b := by
  let W := Submodule.span k (singularLowHessian F)
  have inside : singularLowHessian F ⊆ (W : Set (Vec k n)) := Submodule.subset_span
  have dimW := (affineDim_mono (singularLowHessian_span hom)).trans small
  change affineDim (W : Set (Vec k n)) ≤ ↑(b+1) at dimW
  rw [subspace_affineDim] at dimW
  have cap : finrank k W ≤ b+1 := by exact_mod_cast dimW
  by_cases low : finrank k W ≤ b
  · exact dimAtMost_subset inside (Or.inr ⟨_,subspace_affineDim W,by exact_mod_cast low⟩)
  have ker : finrank k (LinearMap.ker (cubicHessianMap F)) < b := by
    rw [cubicHessianMap_ker hom]
    let D := Fintype.linearCombination k fun i ↦ pderiv i F
    change finrank k (LinearMap.ker D) < b
    have dim : effective F + finrank k (LinearMap.ker D) = n := (vertex_kernel_rank F).2
    omega
  obtain ⟨u,hu,minor⟩ := symmetricFamily_nonzeroMinor_of_dimension (cubicHessianMap F)
    (fun x ↦ (cubicHessianMap_apply hom x) ▸ hessian_isSymm F x) W (by omega)
  rw [cubicHessianMap_apply hom] at minor
  obtain ⟨i,h,j,l,ne⟩ : ∃ i h j l, hessian F u i j * hessian F u h l ≠ hessian F u i l * hessian F u h j := by
    simpa only [twoRowMinorsZero,not_forall] using minor
  let E (a b) := pderiv a (pderiv b F)
  let P := E i j * E h l - E i l * E h j
  have val (x) : eval x P = hessian F x i j * hessian F x h l - hessian F x i l * hessian F x h j := by
    simp [P,E,hessian]
  apply dimAtMost_subset (T := {x : Vec k n | x ∈ W ∧ eval x P = 0})
    (fun x hx ↦ ⟨inside hx,(val x).trans (sub_eq_zero.mpr (hx.2 i h j l))⟩)
  exact subspaceCut_dimension W P cap (fun _ ↦ ⟨u,hu,(val u).symm ▸ sub_ne_zero.mpr ne⟩)

/-- The sevenfold bound in the sevenfold count with large Gauss image. -/
theorem sevenfold_rankOneSingular_dimension [IsAlgClosed k] [CharZero k] {F : Poly k 9}
    (hom : F.IsHomogeneous 3) (rank : 8 ≤ effective F) (small : affineDim (singularCone F) ≤ 4) :
    dimAtMost (singularLowHessian F) 3 :=
  singularLowHessian_dimension (b := 3) hom (by omega) small

end DimensionGrowth
