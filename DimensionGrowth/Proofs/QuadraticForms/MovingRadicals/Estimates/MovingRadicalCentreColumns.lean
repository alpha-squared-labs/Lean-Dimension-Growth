/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalGenericCentre
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPolynomialImageGrid
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SymmetricPrincipalMinor
import TauCeti.Algebra.MvPolynomial.Degrees

/-! The affine frequency image at a rank-r centre. Two coordinates specify
the centre, and r principal columns span its full tangent image. -/
public noncomputable section
open Matrix Module MvPolynomial Submodule
open scoped Classical
namespace DimensionGrowth.MovingRadical
variable {k : Type} [Field k] {N r : ℕ}

/-- Every compatible tangential frequency has a representative using only
the columns of the selected principal block. -/
theorem principalColumnRange (A : Mat k N) (I : Fin r ↪ Fin N) (rank : A.rank=r)
    (minor : (A.submatrix I I).det≠0) : (A.submatrix id I).mulVecLin.range=A.mulVecLin.range := by
  let B := A.submatrix id I
  have sub : B.mulVecLin.range≤A.mulVecLin.range := by
    rw [range_mulVecLin,range_mulVecLin]
    exact span_mono (fun _ ⟨j,hj⟩ ↦ ⟨I j,hj⟩)
  have lower : r≤B.rank := by
    have unit : IsUnit (A.submatrix I I) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr minor)
    have ord : (A.submatrix I I).rank=r := by simpa using Matrix.rank_of_isUnit _ unit
    exact ord.symm.le.trans (B.rank_submatrix_le I id)
  apply Submodule.eq_of_le_of_finrank_le sub
  rw [finrank_range_mulVecLin,finrank_range_mulVecLin,rank]; exact lower

@[expose] def frequencyColumn (P : Pencil k N) (I : Fin r ↪ Fin N) (t : Vec k 2) (y : Vec k r) (s : k) : Vec k N :=
  (P.matrix t).submatrix id I *ᵥ y-s • (fun i ↦ eval t (P.b i))

/-- Polynomial coordinates for the column image over an arbitrary family
of centres, coefficients and scalar sums. -/
@[expose] def frequencyColumnPoly {a : ℕ} (P : Pencil k N) (I : Fin r ↪ Fin N) (t : Fin 2 → Poly k a)
    (y : Fin r → Poly k a) (s : Poly k a) (i : Fin N) : Poly k a :=
  (∑ j,(t 0*C (P.M₀ i (I j))+t 1*C (P.M₁ i (I j)))*y j)-s*aeval t (P.b i)

theorem frequencyColumn_eval {a : ℕ} (P : Pencil k N) (I : Fin r ↪ Fin N) (t : Fin 2 → Poly k a)
    (y : Fin r → Poly k a) (s : Poly k a) (z : Vec k a) (i : Fin N) :
    eval z (frequencyColumnPoly P I t y s i)=frequencyColumn P I ((eval z) ∘ t) ((eval z) ∘ y) (eval z s) i := by
  have read : eval z (aeval t (P.b i))=eval ((eval z) ∘ t) (P.b i) := by
    change aeval (R:=k) z (aeval t (P.b i))=_
    rw [comp_aeval_apply,aeval_eq_eval];rfl
  simp [frequencyColumnPoly,frequencyColumn,map_sum,read,Pencil.matrix,mulVec,dotProduct,Function.comp_def]

theorem frequencyColumn_degree {a : ℕ} (P : Pencil k N) (I : Fin r ↪ Fin N) (t : Fin 2 → Poly k a)
    (y : Fin r → Poly k a) (s : Poly k a) (dt : ∀ j,(t j).totalDegree≤1) (dy : ∀ j,(y j).totalDegree≤1)
    (ds : s.totalDegree≤1) (i : Fin N) : (frequencyColumnPoly P I t y s i).totalDegree≤3 := by
  apply (totalDegree_sub ..).trans (max_le ?_ ?_)
  · apply (totalDegree_finsetSum ..).trans (Finset.sup_le fun j _ ↦ (totalDegree_mul ..).trans ?_)
    have lin : (t 0*C (P.M₀ i (I j))+t 1*C (P.M₁ i (I j))).totalDegree≤1 := (totalDegree_add ..).trans
      (max_le (by simpa using (totalDegree_mul (t 0) (C (P.M₀ i (I j)))).trans (Nat.add_le_add_right (dt 0) _))
        (by simpa using (totalDegree_mul (t 1) (C (P.M₁ i (I j)))).trans (Nat.add_le_add_right (dt 1) _)))
    exact (Nat.add_le_add lin (dy j)).trans (by decide)
  · have db : (aeval t (P.b i)).totalDegree≤2 := (totalDegree_aeval_le (D:=1) (P.b i) (fun j _ ↦ dt j)).trans (by simpa using (P.bquad i).totalDegree_le)
    exact (totalDegree_mul ..).trans (Nat.add_le_add ds db)

end DimensionGrowth.MovingRadical
