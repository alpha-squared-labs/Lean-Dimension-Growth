/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernarySquareModel
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryOutputLine
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareCentre
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOnePencils
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

/-! The two-dimensional scalar fibres of the six-output ternary model.
Every output line in the symmetric rank-one cone is proportional to a
single square. The zero-displacement case is retained. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def sixTernaryEntryIndex : Mat (Fin 6) 3 := !![0,1,2;1,3,4;2,4,5]

def sixTernarySymmetric {k : Type} [Field k] : Vec k 6 →ₗ[k] Mat k 3 where
  toFun y := Matrix.of fun i j ↦ y (sixTernaryEntryIndex i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sixTernarySymmetric_injective {k : Type} [Field k] :
    Function.Injective (sixTernarySymmetric (k:=k)) := by
  intro u v eq
  have entries (i j : Fin 3) : u (sixTernaryEntryIndex i j) = v (sixTernaryEntryIndex i j) := congrFun (congrFun eq i) j
  funext i
  fin_cases i
  · exact entries 0 0
  · exact entries 0 1
  · exact entries 0 2
  · exact entries 1 1
  · exact entries 1 2
  · exact entries 2 2

theorem sixTernarySymmetric_square {k : Type} [Field k] (x : Vec k 3) :
    sixTernarySymmetric (sixTernarySquare x) = vecMulVec x x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sixTernarySymmetric,sixTernaryEntryIndex,sixTernarySquare,vecMulVec] <;> ring

private theorem symmetricEntries {k : Type} [Field k] (y : Vec k 6) :
    (sixTernarySymmetric y).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem rankOne_closedImage {k : Type} [Field k] (M : NormalForms k 3 6)
    (T : Vec k 6 ≃ₗ[k] Vec k 6) (values : ∀ x, T (M.mapValue x) = sixTernarySquare x)
    {v : Vec k 6} (inside : v ∈ zeroLocus k (vanishingIdeal k (Set.range M.mapValue))) :
    (sixTernarySymmetric (T v)).rank ≤ 1 := by
  by_contra high
  obtain ⟨u,w,nz⟩ := (flagFrame_rank_iff_minor (sixTernarySymmetric (T v)) 2).mp (by omega)
  let A : Mat (Poly k 6) 3 := Matrix.of fun i j ↦ X (sixTernaryEntryIndex i j)
  let P := linearPullback T.toLinearMap (A.submatrix u w).det
  have ev (y : Vec k 6) : eval y P = ((sixTernarySymmetric (T y)).submatrix u w).det := by
    rw [show P=_ from rfl,eval_linearPullback,RingHom.map_det,RingHom.mapMatrix_apply]
    exact congrArg Matrix.det (Matrix.ext fun i j ↦ eval_X ..)
  apply nz
  rw [←ev]
  apply inside P
  rintro _ ⟨x,rfl⟩
  change eval (M.mapValue x) P = 0
  rw [ev,values,sixTernarySymmetric_square]
  by_contra minor
  have low := rank_vecMulVec_le x x
  have many := (flagFrame_rank_iff_minor (vecMulVec x x) 2).mpr ⟨u,w,minor⟩
  omega

/-- A symmetric rank-one pencil through a nonzero symmetric square has
both its row and its column on the line of that square. -/
theorem sixTernary_squarePencil {k : Type} [Field k] (A : Mat k 3) (sym : A.IsSymm)
    (p : Vec k 3) (nonzero : p ≠ 0) (low : A.rank ≤ 1) (next : (A+vecMulVec p p).rank ≤ 1) :
    ∃ a : k, A = a • vecMulVec p p := by
  obtain ⟨j,nj⟩ := Function.ne_iff.mp nonzero
  change p j ≠ 0 at nj
  obtain ⟨y,eq⟩ : ∃ y : Vec k 3, A=vecMulVec p y := by
    rcases determinantRankOne_pencil A p p nonzero nonzero low next with direct | ⟨x,eq⟩
    · exact direct
    exact ⟨x,sym.symm.trans ((congrArg Matrix.transpose eq).trans (transpose_vecMulVec ..))⟩
  have relation (i : Fin 3) : p j*y i = p i*y j := by
    simpa only [eq,vecMulVec_apply] using sym.apply i j
  refine ⟨y j/p j,?_⟩
  rw [eq]
  ext i l
  change p i * y l = y j/p j * (p i*p l)
  field_simp
  linear_combination p i * relation l

/-- For any six independent ternary quadrics, at nonzero displacement
a two-dimensional fibre forces the original output frequency to be a
multiple of the displacement output. -/
theorem sixTernary_twoEndpoint_alignment {k : Type} [Field k] [IsAlgClosed k]
    (M : NormalForms k 3 6) {p : Vec k 3} (nonzero : p≠0) (v : Vec k 6)
    (dim : 2 ≤ affineDim (twoEndpointFiber M p v)) : ∃ a : k, v=a • M.mapValue p := by
  obtain ⟨T,values⟩ := sixTernary_outputCoordinates M
  let A := sixTernarySymmetric (T v)
  have line := fiveTernary_twoEndpoint_outputLine M (by decide) p v dim
  have low := rankOne_closedImage M T values (show v ∈ _ from by simpa using line 1 0)
  have next := rankOne_closedImage M T values (show v+M.mapValue p ∈ _ from by simpa using line 1 1)
  rw [map_add,map_add,values,sixTernarySymmetric_square] at next
  obtain ⟨a,eq⟩ := sixTernary_squarePencil A (symmetricEntries _) p nonzero low next
  refine ⟨a,(sixTernarySymmetric_injective.comp T.injective) ?_⟩
  change A=sixTernarySymmetric (T (a • M.mapValue p))
  rw [map_smul,map_smul,values,sixTernarySymmetric_square,eq]

/-- The high-fibre stratum has codimension at least five in the nine
displacement and output variables. At zero displacement the closed
quadratic image itself has dimension at most three. -/
theorem sixTernary_twoEndpoint_codimension {k : Type} [Field k] [IsAlgClosed k] (M : NormalForms k 3 6) :
    codimAtLeast {z : Vec k (3+6) | 2 ≤ affineDim (twoEndpointFiber M (front z) (back z))} 5 := by
  let S := zeroLocus k (vanishingIdeal k (Set.range M.mapValue))
  let W := {z : Vec k (3+6) | front z=0 ∧ back z∈S}
  let P : Fin (3+6) → Poly k (6+0) := Fin.append (fun _ ↦ 0) (fun i ↦ X (i.castAdd 0))
  have small : dimAtMost W 4 := by
    apply dimAtMost_subset (T:=parametrizedImage (a:=0) S P)
    · rintro z ⟨zero,inside⟩
      refine ⟨back z,inside,Fin.elim0,funext fun i ↦ ?_⟩
      cases i using Fin.addCases with
      | left i =>
        change eval _ (P (i.castAdd 6)) = front z i
        rw [show P (i.castAdd 6)=0 from Fin.append_left ..,zero,map_zero,Pi.zero_apply]
      | right j => simp [P,back]
    · apply dimAtMost_of_affineDim_le
      exact (parametrizedImage_dimension S P).trans (by
        simpa using (ternaryClosedImage_dim M).trans (by decide : (3:WithBot ℕ∞) ≤ 4))
  have combined := dimAtMost_union (ternaryEndpoint_proportional_dimension M) small
  apply Or.inr
  refine ⟨by decide,affineDim_le_of_dimAtMost (dimAtMost_subset ?_ combined)⟩
  intro z hz
  by_cases zero : front z=0
  · refine Or.inr ⟨zero,?_⟩
    simpa only [one_smul,zero_smul,add_zero] using fiveTernary_twoEndpoint_outputLine M (by decide)
      (front z) (back z) hz 1 0
  exact Or.inl (sixTernary_twoEndpoint_alignment M zero (back z) hz)

end DimensionGrowth
