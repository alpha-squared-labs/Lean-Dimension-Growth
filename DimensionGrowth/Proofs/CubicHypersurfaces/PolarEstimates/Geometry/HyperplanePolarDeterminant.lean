/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TangentPolarTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldSectionRank
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.Degrees

/-! A degree-twelve test for retaining four effective variables when
the normal of a cubic surface section varies. The four rows evaluate
quadratic first derivatives at fixed vectors of the original frame. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def evaluatedGradient {ι : Type*} (G : Poly k 4) (x : ι → Vec k 4) : Matrix ι (Fin 4) k :=
  Matrix.of fun i j ↦ eval (x i) (pderiv j G)

private theorem evaluatedGradient_mul {ι : Type*} (G : Poly k 4) (x : ι → Vec k 4) (z : Vec k 4) (i : ι) :
    (evaluatedGradient G x).mulVec z i = eval (x i) (polar G z) := by
  simp [evaluatedGradient,mulVec,dotProduct,polar,smul_eq_C_mul,mul_comm]

private theorem polarInjective_iff (G : Poly k 4) :
    Function.Injective (Fintype.linearCombination k (fun i ↦ pderiv i G)) ↔ effective G = 4 := by
  let D := Fintype.linearCombination k (fun i ↦ pderiv i G)
  have dim : effective G + finrank k (LinearMap.ker D) = 4 := (vertex_kernel_rank G).2
  rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero]
  change finrank k (LinearMap.ker D) = 0 ↔ _
  omega

/-- Four evaluations of the first derivatives detect full effective rank. -/
theorem cubic_polarRank_test [CharZero k] (G : Poly k 4) (hom : G.IsHomogeneous 3) :
    effective G = 4 ↔ ∃ x : Fin 4 → Vec k 4, (evaluatedGradient G x).det ≠ 0 := by
  classical
  constructor
  · intro full
    let grid (a : Fin 4 → Fin 3) (j) : k := (a j).val
    let M := evaluatedGradient G grid
    have inj : Function.Injective M.mulVecLin := by
      apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
      intro z hz
      apply ((polarInjective_iff G).mpr full)
      rw [map_zero]
      change polar G z = 0
      by_contra nz
      obtain ⟨a,hit⟩ := boundedPolynomialValue _ nz (cubicPolar_homogeneous hom z).totalDegree_le
      exact hit ((evaluatedGradient_mul G grid z a).symm.trans (congrFun hz a))
    obtain ⟨rows,minor⟩ := exists_row_minor M (Matrix.mulVec_injective_iff.mp inj)
    exact ⟨grid ∘ rows,minor⟩
  · rintro ⟨x,det⟩
    let M := evaluatedGradient G x
    have inj : Function.Injective M.mulVecLin :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr det))
    apply (polarInjective_iff G).mp (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_))
    intro z hz
    apply inj
    rw [map_zero]
    funext i
    exact (evaluatedGradient_mul G x z i).trans ((congrArg (eval (x i)) (show polar G z = 0 from hz)).trans (map_zero _))

/-- Coordinates of a fixed vector projected to the varying hyperplane
in the chart with pivot j. These are linear polynomials in the normal. -/
def hyperplaneProjectedCoords (j : Fin n) (v : Vec k n) (i : Fin n) : Poly k n :=
  X j * C (v i) - linForm v * C ((Pi.single j (1:k) : Vec k n) i)

theorem hyperplaneProjectedCoords_value (j : Fin n) (v a : Vec k n) (i : Fin n) :
    eval a (hyperplaneProjectedCoords j v i) = tangentDirectionMap a j v i := by
  simp [hyperplaneProjectedCoords,tangentDirectionMap_apply,linForm,dot,smul_eq_mul]

theorem hyperplaneProjectedCoords_degree (j : Fin n) (v : Vec k n) (i : Fin n) :
    (hyperplaneProjectedCoords j v i).totalDegree ≤ 1 := by
  have d : (linForm v).IsHomogeneous 1 :=
    (homogeneousSubmodule (Fin n) k 1).sum_mem fun l _ ↦ (isHomogeneous_X k l).C_mul _
  exact (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans (by simp))
    ((totalDegree_mul ..).trans (by simpa using d.totalDegree_le)))

def projectedPolarPolynomial (j : Fin n) (h v : Vec k n) (F : Poly k n) : Poly k n :=
  ∑ i, hyperplaneProjectedCoords j v i * aeval (hyperplaneProjectedCoords j h) (pderiv i F)

theorem projectedPolarPolynomial_value (j : Fin n) (h v a : Vec k n) (F : Poly k n) :
    eval a (projectedPolarPolynomial j h v F) =
      eval (tangentDirectionMap a j h) (polar F (tangentDirectionMap a j v)) := by
  have val (g : Poly k n) : eval a (aeval (hyperplaneProjectedCoords j h) g) = eval (tangentDirectionMap a j h) g := by
    change aeval (R := k) a (aeval _ g) = _
    rw [comp_aeval_apply]
    simp only [MvPolynomial.aeval_eq_eval,hyperplaneProjectedCoords_value]
  simp only [projectedPolarPolynomial,map_sum,map_mul,val,hyperplaneProjectedCoords_value,polar,smul_eq_C_mul,eval_C]

theorem projectedPolarPolynomial_degree (j : Fin n) (h v : Vec k n) {F : Poly k n} (hom : F.IsHomogeneous 3) :
    (projectedPolarPolynomial j h v F).totalDegree ≤ 3 := by
  apply totalDegree_finsetSum_le
  intro i _
  have le := totalDegree_aeval_le (D := 1) (pderiv i F) (fun l _ ↦ hyperplaneProjectedCoords_degree j h l)
  rw [Nat.mul_one] at le
  have quad : (pderiv i F).IsHomogeneous 2 := hom.pderiv
  exact (totalDegree_mul ..).trans (Nat.add_le_add (hyperplaneProjectedCoords_degree j v i) (le.trans quad.totalDegree_le))

def projectedPolarMatrix (j : Fin n) (J : Vec k 4 →ₗ[k] Vec k n) (x : Fin 4 → Vec k 4) (F : Poly k n) :
    Matrix (Fin 4) (Fin 4) (Poly k n) :=
  Matrix.of fun l i ↦ projectedPolarPolynomial j (J (x l)) (J (Pi.single i 1)) F

theorem projectedPolarMatrix_det (j : Fin n) (J : Vec k 4 →ₗ[k] Vec k n) (x : Fin 4 → Vec k 4)
    (F : Poly k n) (a : Vec k n) :
    eval a (projectedPolarMatrix j J x F).det =
      (evaluatedGradient (linearPullback ((tangentDirectionMap a j).comp J) F) x).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext l i
  let L := (tangentDirectionMap a j).comp J
  have pol : pderiv i (linearPullback L F) = linearPullback L (polar F (L (Pi.single i 1))) := by
    simpa only [polar,Pi.single_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      using polar_linearPullback L F (Pi.single i 1)
  change eval a (projectedPolarPolynomial j (J (x l)) (J (Pi.single i 1)) F) = eval (x l) (pderiv i (linearPullback L F))
  rw [projectedPolarPolynomial_value,pol,eval_linearPullback]
  rfl

theorem projectedPolarMatrix_degree (j : Fin n) (J : Vec k 4 →ₗ[k] Vec k n) (x : Fin 4 → Vec k 4)
    {F : Poly k n} (hom : F.IsHomogeneous 3) : (projectedPolarMatrix j J x F).det.totalDegree ≤ 12 :=
  (totalDegree_det_le (M := projectedPolarMatrix j J x F) (fun i l ↦ projectedPolarPolynomial_degree j _ _ hom)).trans (by decide)

end DimensionGrowth
