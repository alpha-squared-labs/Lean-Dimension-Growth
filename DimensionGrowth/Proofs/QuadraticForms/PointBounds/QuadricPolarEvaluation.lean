/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeConormalRank
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TernaryPolarPencil
import Mathlib.Algebra.MvPolynomial.Funext

/-! Comparing the polar map at a point with the polar map in the
function field. A quadratic form singular at a chosen point cuts one
linear condition out of the generic conormal space. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}

@[expose] def polarEvaluation (x : Vec L n) : Poly k n →ₗ[k] Vec L n :=
  LinearMap.pi fun i ↦ (aeval x).toLinearMap.comp (pderiv i).toLinearMap

theorem conormalSpan_basis (x : Vec L n) (W : Submodule k (Poly k n)) [Module.Finite k W] :
    let b := finBasis k W
    Submodule.span L (Set.range fun j ↦ genericGradient x (b j).val) = conormalSpan x W := by
  let b := finBasis k W
  let Z := Submodule.span L (Set.range fun j ↦ genericGradient x (b j).val)
  apply le_antisymm
  · exact Submodule.span_mono (by rintro _ ⟨j,rfl⟩; exact ⟨_,(b j).property,rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨f,hf,rfl⟩
  let D := (polarEvaluation (k := k) x).comp W.subtype
  change D ⟨f,hf⟩ ∈ Z
  rw [← b.sum_repr ⟨f,hf⟩,map_sum]
  apply (Z.restrictScalars k).sum_mem
  intro j _
  rw [map_smul]
  exact (Z.restrictScalars k).smul_mem _ (Submodule.subset_span (Set.mem_range_self j) :
    genericGradient x (b j).val∈Z)

/-- The image dimension of the entire family of polars at one ordinary
point is at most the dimension spanned by the generic polars. -/
theorem polarEvaluation_rank_le (x : Vec L n) (p : Vec k n)
    (special : ∀ f : Poly k n, aeval x f=0 → eval p f=0)
    (W : Submodule k (Poly k n)) [Module.Finite k W] :
    finrank k ((polarEvaluation p).domRestrict W).range ≤ finrank L (conormalSpan x W) := by
  let b := finBasis k W
  let M : Matrix (Fin n) (Fin (finrank k W)) (Poly k n) := fun i j ↦ pderiv i (b j).val
  have ground : ((polarEvaluation p).domRestrict W).range = conormalSpan (L := k) p W := by
    change (polarEvaluation p ∘ₗ W.subtype).range = _
    rw [LinearMap.range_comp,Submodule.range_subtype]
    change W.map (polarEvaluation p) = Submodule.span k ((polarEvaluation (k := k) p) '' (W : Set (Poly k n)))
    rw [← Submodule.map_span,Submodule.span_eq]
  have compare := matrix_rank_specialization M (aeval x).toRingHom (eval p) special
  rw [ground,← conormalSpan_basis p W,← conormalSpan_basis x W]
  change finrank k (Submodule.span k (Set.range (M.map (eval p)).col)) ≤
    finrank L (Submodule.span L (Set.range (M.map (aeval x)).col))
  rw [finrank_span_range_col,finrank_span_range_col]
  exact compare

/-- The two arguments of the polar of a quadric can be interchanged. -/
theorem quadraticGradient_swap (p z : Vec k n) {q : Poly k n} (hom : q.IsHomogeneous 2) :
    p ⬝ᵥ genericGradient z q = z ⬝ᵥ genericGradient p q := by
  obtain ⟨M,sym,rows,_⟩ := quadric_gradient hom
  have eq (u : Vec k n) : genericGradient u q = M *ᵥ u := by
    funext i
    change eval u (pderiv i q) = _
    rw [rows,show eval u (linForm (M i)) = M i ⬝ᵥ u by simp [linForm,dotProduct]]
    rfl
  rw [eq,eq, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, sym.eq]

/-- A linear form vanishing on a spanning set has zero coefficient
vector. This applies twice to the polar of a nonzero quadric. -/
theorem spanning_dot_eq_zero {S : Set (Vec k n)} (spans : Submodule.span k S=⊤)
    {v : Vec k n} (van : ∀ p ∈ S, p ⬝ᵥ v=0) : v=0 := by
  let f : Vec k n →ₗ[k] k := Fintype.linearCombination k v
  have sub : Submodule.span k S ≤ f.ker := Submodule.span_le.mpr (fun p hp ↦ van p hp)
  apply dotProduct_eq_zero
  intro z
  rw [dotProduct_comm]
  exact sub (spans ▸ Submodule.mem_top)

end DimensionGrowth
