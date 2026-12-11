/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankTwoLifts
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankTwoMixed
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantSectionRankOne
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryBaseFreeCoordinates

/-! For a rank-two centre a wholly singular determinant line has a
rational binary reduction. Its adjugate supplies a normal to the
image plane without diagonalizing the binary quadratic form. -/

public noncomputable section
open Matrix Module
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- Rational equation of the centre plane and the scalar in its
rank-one adjugate. Neither requires extracting a square root. -/
theorem fiveTernary_rankTwo_planeNormal (c : Vec k 6) (rank : (sixTernarySymmetric c).rank=2) :
    ∃ (n : Vec k 3) (a : k), n≠0 ∧ a≠0 ∧ (sixTernarySymmetric c).adjugate=a • vecMulVec n n ∧
      ∀ x, x∈(sixTernarySymmetric c).mulVecLin.range ↔ dot n x=0 := by
  let N := sixTernarySymmetric c
  have ar : N.adjugate.rank=1 := determinantSplit_adjugateRankTwo N rank
  obtain ⟨j,n,v,one,rep⟩ := determinantRankOne_normalized N.adjugate ar.le
  have sym : N.adjugate.IsSymm := (symmetricEntries_symm c).adjugate
  have row (i : Fin 3) : v i=v j*n i := by
    simpa only [rep,vecMulVec_apply,one,one_mul,mul_comm (n i)] using sym.apply i j
  have repr : N.adjugate=(v j) • vecMulVec n n := by
    rw [rep]
    ext i l
    change n i*v l=v j*(n i*n l)
    rw [row l]
    ring
  have nz : n≠0 := fun zero ↦ zero_ne_one ((congrFun zero j).symm.trans one)
  have unit : v j≠0 := fun zero ↦ by simp [repr,zero] at ar
  refine ⟨n,v j,nz,unit,repr,fun x ↦ ?_⟩
  rw [ternary_rankTwo_adjugateKernel _ rank,LinearMap.mem_ker]
  change N.adjugate *ᵥ x=0 ↔ n ⬝ᵥ x=0
  rw [repr,smul_mulVec,vecMulVec_mulVec]
  rw [op_smul_eq_smul]
  simp [smul_eq_zero,unit,nz]

private theorem trace_zero_of_singularLine [NeZero (2:k)] (U N : Mat k 3)
    (dense : ∀ t : k,(U+t • N).det=0) : (N.adjugate*U).trace=0 := by
  have plus : (N+U).det=0 := by simpa [add_comm] using dense 1
  have minus : (N-U).det=0 := by
    have h : (U-N).det=0 := by simpa only [neg_one_smul,←sub_eq_add_neg] using dense (-1)
    rw [show N-U= -(U-N) by abel,det_neg,h,mul_zero]
  have base : U.det=0 := by simpa using dense 0
  exact (mul_eq_zero.mp (by simpa only [plus,minus,base,mul_zero,sub_zero] using
    determinantField_tracePolarization N U)).resolve_left (NeZero.ne _)

/-- If the displacement lies in the image plane and the determinant
vanishes on its whole lift line, both endpoints in every nonopposite
scalar pair lie in that plane. This includes the zero output fibre. -/
theorem fiveTernary_rankTwo_denseEndpoints [NeZero (2:k)] (L : Vec k 6 →ₗ[k] Vec k 5)
    (c u : Vec k 6) (ker : L.ker=k ∙ c) (rank : (sixTernarySymmetric c).rank=2)
    (dense : ternaryPencilDet u c=0) (p : Vec k 3) (inside : p∈(sixTernarySymmetric c).mulVecLin.range)
    (b r : k) (active : b+r≠0) (x : Vec k 3)
    (value : L (-(b • sixTernarySquare x+r • sixTernarySquare (x+p)))=L u) :
    x∈(sixTernarySymmetric c).mulVecLin.range ∧ (x+p)∈(sixTernarySymmetric c).mulVecLin.range := by
  let N := sixTernarySymmetric c
  let z := -(b • sixTernarySquare x+r • sixTernarySquare (x+p))
  let Y := sixTernarySymmetric z
  obtain ⟨n,a,_,na,repr,plane⟩ := fiveTernary_rankTwo_planeNormal c rank
  change N.adjugate=a • vecMulVec n n at repr
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp
    (show z-u∈k ∙ c from ker ▸ (show z-u∈L.ker by rw [LinearMap.mem_ker,map_sub,value,sub_self]))
  have liftEq : z=u+s • c := by rw [hs]; abel
  have singular (t : k) : (Y+t • N).det=0 := by
    have eq : Y+t • N=sixTernarySymmetric (u+(s+t) • c) := by
      simp only [Y,N,liftEq,add_smul,map_add,map_smul,add_assoc]
    rw [eq,←ternaryPencilDet_eval,dense,Polynomial.eval_zero]
  have tr := trace_zero_of_singularLine Y N singular
  have pair : n ⬝ᵥ p=0 := (plane p).mp inside
  have vanish : a*(b+r)*(n ⬝ᵥ x)^2=0 := by
    change (N.adjugate*sixTernarySymmetric (-(b • sixTernarySquare x+r • sixTernarySquare (x+p)))).trace=0 at tr
    simp only [repr,map_neg,map_add,map_smul,sixTernarySymmetric_square,mul_neg,mul_add,Matrix.mul_smul,Matrix.smul_mul,
      vecMulVec_mul_vecMulVec,trace_neg,trace_add,trace_smul,trace_vecMulVec,dotProduct_smul,smul_eq_mul,
      dotProduct_add,pair,add_zero] at tr
    linear_combination -tr
  have px := (plane x).mpr ((pow_eq_zero_iff (by decide : 2≠0)).mp ((mul_eq_zero.mp vanish).resolve_left (mul_ne_zero na active)))
  exact ⟨px,(sixTernarySymmetric c).mulVecLin.range.add_mem px inside⟩

end DimensionGrowth
