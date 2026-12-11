/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalCurveFrequency
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! The columns of the chosen principal block are augmented by the
quadratic output and by a constant frequency. A full column minor
provides one homogeneous equation controlling all exceptional directions. -/
public noncomputable section
open Matrix Module MvPolynomial Submodule Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
variable {k : Type} [Field k] {N r s : ℕ}

@[expose] def appendColumn {R : Type} (A : Matrix (Fin N) (Fin r) R) (v : Vec R N) :
    Matrix (Fin N) (Fin (r+1)) R := Matrix.of fun i ↦ Fin.snoc (α:=fun _ ↦ R) (A i) (v i)

theorem appendColumn_range (A : Matrix (Fin N) (Fin r) k) (v : Vec k N) :
    (appendColumn A v).mulVecLin.range=A.mulVecLin.range⊔k ∙ v := by
  rw [range_mulVecLin,range_mulVecLin]
  have first (j) : (appendColumn A v).col (Fin.castSucc j)=A.col j := by ext i;simp [appendColumn,Matrix.col]
  have last : (appendColumn A v).col (Fin.last r)=v := by ext i;simp [appendColumn,Matrix.col]
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    cases j using Fin.lastCases with
    | last => rw [last]; exact mem_sup_right (mem_span_singleton_self _)
    | cast j => rw [first]; exact mem_sup_left (subset_span (Set.mem_range_self _))
  · apply sup_le
    · apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact first j ▸ subset_span (Set.mem_range_self _)
    · apply (span_singleton_le_iff_mem _ _).mpr
      exact (congrArg (fun x ↦ x∈span k (Set.range (appendColumn A v).col)) last).mp (subset_span (Set.mem_range_self _))

theorem appendColumn_fullRank (A : Matrix (Fin N) (Fin r) k) (v : Vec k N) (rank : A.rank=r) :
    (appendColumn A v).rank=r+1 ↔ v∉A.mulVecLin.range := by
  rw [←finrank_range_mulVecLin,appendColumn_range]
  by_cases inside : v∈A.mulVecLin.range
  · rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr inside),finrank_range_mulVecLin,rank]
    simp [inside]
  · rw [Submodule.finrank_sup_span_singleton inside,finrank_range_mulVecLin,rank];simp [inside]

theorem appendColumn_map {R S : Type} (f : R → S) (A : Matrix (Fin N) (Fin r) R) (v : Vec R N) :
    (appendColumn A v).map f=appendColumn (A.map f) (f ∘ v) := by
  ext i j;cases j using Fin.lastCases <;> simp [appendColumn]

private theorem columnWeights (A : Mat (Poly k s) r) (d : Fin r → ℕ) (hom : ∀ i j,(A i j).IsHomogeneous (d j)) :
    A.det.IsHomogeneous (∑ j,d j) := by
  rw [Matrix.det_apply]
  apply IsHomogeneous.sum
  intro σ _
  have prod := IsHomogeneous.prod univ (fun j ↦ A (σ j) j) d (fun j _ ↦ hom (σ j) j)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h
  · simpa [h] using prod
  · simp [h];exact (homogeneousSubmodule _ k _).neg_mem prod

/-- A ground member of full column rank gives a homogeneous determinant of
degree equal to the sum of the column degrees. Every rank-drop direction
is contained in its projective zero set. -/
theorem augmentedMinor (A : Matrix (Fin N) (Fin r) (Poly k 2)) (d : Fin r → ℕ)
    (hom : ∀ i j,(A i j).IsHomogeneous (d j)) (p : Vec k 2) (rank : (A.map (eval p)).rank=r) :
    ∃ D : Poly k 2,D.IsHomogeneous (∑ j,d j) ∧ eval p D≠0 ∧
      ∀ t : Vec k 2,eval t D≠0 → (A.map (eval t)).rank=r := by
  let B := A.map (eval p)
  have independent : LinearIndependent k B.col := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,B.finrank_span_range_col,Fintype.card_fin];exact rank.symm)
  obtain ⟨I,nz⟩ := exists_row_minor B independent
  let D := (A.submatrix I id).det
  have value (t : Vec k 2) : eval t D=((A.map (eval t)).submatrix I id).det := by
    rw [show D=(A.submatrix I id).det from rfl,RingHom.map_det];rfl
  refine ⟨D,columnWeights _ d (fun i j ↦ hom (I i) j),value p ▸ nz,?_⟩
  intro t live
  have unit : IsUnit ((A.map (eval t)).submatrix I id) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr ((value t) ▸ live))
  have rk : ((A.map (eval t)).submatrix I id).rank=r := by simpa using Matrix.rank_of_isUnit _ unit
  exact le_antisymm (by simpa using (A.map (eval t)).rank_le_card_width)
    (rk.symm.le.trans ((A.map (eval t)).rank_submatrix_le I id))

@[expose] def principalColumns (P : Pencil k N) (I : Fin r ↪ Fin N) : Matrix (Fin N) (Fin r) (Poly k 2) :=
  (pencilPolynomial P).submatrix id I

theorem principalColumns_hom (P : Pencil k N) (I : Fin r ↪ Fin N) (i j) :
    (principalColumns P I i j).IsHomogeneous 1 := by
  change (X (0:Fin 2)*C (P.M₀ i (I j))+X 1*C (P.M₁ i (I j))).IsHomogeneous 1
  rw [mul_comm (X 0),mul_comm (X 1)]
  exact ((isHomogeneous_X k _).C_mul _).add ((isHomogeneous_X k _).C_mul _)

theorem principalColumns_eval (P : Pencil k N) (I : Fin r ↪ Fin N) (t : Vec k 2) :
    (principalColumns P I).map (eval t)=(P.matrix t).submatrix id I := by rw [←P.eval_matrix t];rfl

end DimensionGrowth.MovingRadical
