/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryBinaryDifferential
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryOppositeRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! On y=0, at a nonzero binary displacement, rank at most two forces
the tangential displacement into an affine line in the original m coordinates. -/
public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth
variable {k : Type} [Field k] {m : ℕ}

private theorem restrictedBinaryJacobian (B : Fin m → Poly k 3) (t : Vec k 2) :
    (jacobian B (flagTailLift t)).submatrix id Fin.succ=jacobian (quadricZeroCentreRestriction B) t := by
  ext i j
  have vec : flagTailLift (Pi.single j (1:k))=Pi.single j.succ 1 := by
    funext s
    cases s using Fin.cases with
    | zero => simp [flagTailLift]
    | succ s => simp [flagTailLift,Pi.single_apply]
  have eq := congrArg (eval t) (polar_linearPullback flagTailLift (B i) (Pi.single j (1:k)))
  rw [eval_linearPullback,vec] at eq
  simpa [polar,Pi.single_apply,jacobian,quadricZeroCentreRestriction] using eq.symm

/-- The last two columns of the mixed block equal the Jacobian of the
original binary restrictions, even at a common zero of those quadrics. -/
theorem largeTernary_mixedBinaryRank (M : Mat k m) (B : Fin m → Poly k 3) (d : Vec k m) (t : Vec k 2) :
    (jacobian (quadricZeroCentreRestriction B) t).rank≤(largeTernaryMixedColumns M B d (flagTailLift t)).rank := by
  let A := largeTernaryMixedColumns M B d (flagTailLift t)
  have eq : A.submatrix id Fin.succ=jacobian (quadricZeroCentreRestriction B) t := by
    rw [←restrictedBinaryJacobian B t]
    ext i j
    simp [A,largeTernaryMixedColumns]
  exact eq ▸ A.rank_submatrix_le id Fin.succ

/-- Every fixed nonzero binary displacement imposes at least m−1
conditions on the tangential shift for the mixed block to have rank ≤1.
This includes base directions common to all binary quadrics. -/
theorem largeTernary_lowMixedFibre [IsAlgClosed k] [NeZero (2:k)] (M : Mat k m) (det : M.det≠0)
    (B : Fin m → Poly k 3) (hom : ∀ i,(B i).IsHomogeneous 2)
    (rank : 2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (t : Vec k 2) (nt : t≠0) :
    dimAtMost {d : Vec k m | (largeTernaryMixedColumns M B d (flagTailLift t)).rank≤1} 1 := by
  classical
  let p := flagTailLift t
  let D := jacobian (quadricZeroCentreRestriction B) t
  have nonzero := (largeTernary_binaryDifferential _ (fun i ↦ homogeneous_linearPullback _ (hom i)) rank).2 t nt
  obtain ⟨j,nj⟩ : ∃ j,D.col j≠0 := by
    by_contra! none
    apply nonzero
    ext i j
    exact congrFun (none j) i
  let b := D.col j
  let a := (jacobian B p).col 0
  let dir := (2:k)⁻¹ • (M⁻¹ *ᵥ b)
  let off := (2:k)⁻¹ • (M⁻¹ *ᵥ a)
  let P : Fin m → Poly k (1+0) := fun i ↦ X 0 * C (dir i)-C (off i)
  let U := (Set.univ : Set (Vec k 1))
  apply dimAtMost_of_affineDim_le
  apply (affineDim_mono (T:=parametrizedImage U P) ?_).trans
  · simpa only [U,affineDim_univ,Nat.cast_zero,add_zero] using parametrizedImage_dimension U P
  intro d low
  let A := largeTernaryMixedColumns M B d p
  have tail : A.col j.succ=b := by
    funext i
    have eq := congrFun (congrFun (restrictedBinaryJacobian B t) i) j
    simpa [A,largeTernaryMixedColumns,b,D,p,Matrix.col,Matrix.of_apply] using eq
  have head : A.col 0=(2:k) • (M *ᵥ d)+a := by
    funext i
    simp [A,largeTernaryMixedColumns,a,Matrix.col,smul_eq_mul]
  let V := Submodule.span k (Set.range A.col)
  have line : k ∙ b=V := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr ?_)
    · rw [finrank_span_singleton nj]
      exact A.finrank_span_range_col.le.trans low
    · exact tail ▸ Submodule.subset_span (Set.mem_range_self j.succ)
  have col : A.col 0∈k ∙ b := line ▸ Submodule.subset_span (Set.mem_range_self 0)
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp col
  rw [head] at hs
  have twice : (2:k) • (M *ᵥ d)=s • b-a := by rw [hs,add_sub_cancel_right]
  have back := congrArg (fun w : Vec k m ↦ (2:k)⁻¹ • (M⁻¹ *ᵥ w)) twice
  simp only [mulVec_smul,mulVec_mulVec,M.nonsing_inv_mul det.isUnit,one_mulVec,
    inv_smul_smul₀ (NeZero.ne (2:k)),mulVec_sub,smul_sub,smul_comm (2:k)⁻¹ s] at back
  refine ⟨![s],Set.mem_univ _,Fin.elim0,?_⟩
  funext i
  simpa [P,dir,off,smul_eq_mul] using (congrFun back i).symm

end DimensionGrowth
