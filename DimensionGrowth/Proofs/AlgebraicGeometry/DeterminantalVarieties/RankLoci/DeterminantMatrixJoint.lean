/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantLevelFourMask
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import Mathlib.FieldTheory.Separable

/-! Coordinates for the joint displacement and frequency of a full ternary
determinant. The frequency is the first block, so projection onto the final
block keeps the displacement fixed. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

def determinantJointFrequency (k : Type) [Field k] : Vec k (9+9) →ₗ[k] Mat k 3 :=
  (ternaryMatrixFrame k).toLinearMap.comp (LinearMap.pi fun i ↦ LinearMap.proj (i.castAdd 9))

def determinantJointShift (k : Type) [Field k] : Vec k (9+9) →ₗ[k] Mat k 3 :=
  (ternaryMatrixFrame k).toLinearMap.comp (LinearMap.pi fun i ↦ LinearMap.proj (i.natAdd 9))

def determinantJointPoint (H A : Mat k 3) : Vec k (9+9) :=
  Fin.append ((ternaryMatrixFrame k).symm A) ((ternaryMatrixFrame k).symm H)

@[simp] theorem determinantJointFrequency_append (a h : Vec k 9) :
    determinantJointFrequency k (Fin.append a h)=ternaryMatrixFrame k a :=
  congrArg (ternaryMatrixFrame k) (funext fun i ↦ Fin.append_left a h i)

@[simp] theorem determinantJointShift_append (a h : Vec k 9) :
    determinantJointShift k (Fin.append a h)=ternaryMatrixFrame k h :=
  congrArg (ternaryMatrixFrame k) (funext fun i ↦ Fin.append_right a h i)

@[simp] theorem determinantJointFrequency_point (H A : Mat k 3) :
    determinantJointFrequency k (determinantJointPoint H A)=A := by simp [determinantJointPoint]

@[simp] theorem determinantJointShift_point (H A : Mat k 3) :
    determinantJointShift k (determinantJointPoint H A)=H := by simp [determinantJointPoint]

theorem determinantJoint_dimension_mono {n d e : ℕ} {S : Set (Vec k n)}
    (h : dimAtMost S d) (le : d≤e) : dimAtMost S e :=
  h.imp_right fun ⟨r,eq,bound⟩ ↦ ⟨r,eq,bound.trans (by exact_mod_cast le)⟩

theorem determinantMatrix_rankOneDimension [Infinite k] :
    dimAtMost {a : Vec k 9 | (ternaryMatrixFrame k a).rank≤1} 5 :=
  dimAtMost_subset (T:=(ternaryMatrixFrame k).symm '' {M : Mat k 3 | M.rank≤1})
    (fun a ha ↦ ⟨_,ha,(ternaryMatrixFrame k).symm_apply_apply a⟩)
    (determinantRankOne_image_dimension (ternaryMatrixFrame k).symm.toLinearMap)

theorem determinantMatrix_levelFourGeometry :
    ∃ b, ∀ (k : Type) [Field k] [Infinite k] [NeZero (3:k)],
    ∃ S : Set (Vec k (9+9)), complexity S b ∧ dimAtMost S 17 ∧
      ∀ (H A : Mat k 3), determinantLevelFourMask H A=0 → determinantJointPoint H A∈S := by
  obtain ⟨D,degree⟩ := determinantLevelFourMask_degree
  refine ⟨18+(D+1)+1,?_⟩
  intro k _ _ _
  let H := determinantJointShift k
  let A := determinantJointFrequency k
  let P := determinantLevelFourMask (determinantLinearMatrix H) (determinantLinearMatrix A)
  have deg := degree k 18 _ _ (determinantLinearMatrix_degree H) (determinantLinearMatrix_degree A)
  have value (z : Vec k (9+9)) : eval z P=determinantLevelFourMask (H z) (A z) := by
    rw [show P=determinantLevelFourMask _ _ from rfl,determinantLevelFourMask_map,
      determinantLinearMatrix_eval,determinantLinearMatrix_eval]
  let g := Infinite.natEmbedding k
  let a (i : Fin 3) := g (i.val+1)-g 0
  have inj : Function.Injective a := by
    intro i j eq
    have d := congrArg (·+g 0) eq
    simp only [a,sub_add_cancel] at d
    exact Fin.ext (Nat.add_right_cancel (g.injective d))
  let M := Matrix.diagonal a
  have invert : M.det≠0 := by
    rw [show M=Matrix.diagonal a from rfl,det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ eq ↦ Nat.succ_ne_zero i.val (g.injective (sub_eq_zero.mp eq))
  have witness : determinantLevelFourMask (1:Mat k 3) M≠0 := by
    apply determinantLevelFourMask_of_separable
    · simpa only [det_one,mul_one] using invert
    rw [mul_one,show M=Matrix.diagonal a from rfl,Matrix.charpoly_diagonal]
    exact Polynomial.separable_prod_X_sub_C_iff.mpr inj
  have nonzero : P≠0 := by
    intro zero
    have atPoint := value (determinantJointPoint 1 M)
    simp only [H,A,determinantJointShift_point,determinantJointFrequency_point,zero,map_zero] at atPoint
    exact witness atPoint.symm
  let chart : Chart k (9+9) := ⟨[P],[]⟩
  have bounded : chart.bounded (D+1) := by
    simp [chart,Chart.bounded,(show P.totalDegree≤D from deg).trans (Nat.le_succ D)]
  refine ⟨{z | eval z P=0},?_,hypersurface_dimAtMost (d:=17) nonzero,?_⟩
  · simpa [chart,Chart.carrier] using Chart.complexity_carrier bounded
  intro h a bad
  change eval _ P=0
  rw [value]
  simpa only [H,A,determinantJointShift_point,determinantJointFrequency_point] using bad

theorem determinantMatrix_levelSevenGeometry :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k],
    ∃ S : Set (Vec k (9+9)), complexity S b ∧ dimAtMost S 5 ∧
      ∀ (H A : Mat k 3), detExceptional 7 H A → determinantJointPoint H A∈S := by
  obtain ⟨r,rank⟩ := determinantFrame_rankLtComplexity (9+9) 2 1
  obtain ⟨s,nil⟩ := determinantFrame_rankLtComplexity (9+9) 1 1
  refine ⟨r+s+r*s,?_⟩
  intro k _ _
  let H := determinantJointShift k
  let A := determinantJointFrequency k
  let S := {z : Vec k (9+9) | (H z).rank<2 ∧ A z=0}
  have complex : complexity S (r+s+r*s) := by
    have left : complexity {z | (H z).rank<2} r := by
      simpa only [determinantLinearMatrix_eval] using rank k _ (determinantLinearMatrix_degree H)
    have right : complexity {z | A z=0} s := by
      simpa only [determinantLinearMatrix_eval,determinantFrame_rankLtOne] using nil k _ (determinantLinearMatrix_degree A)
    exact left.inter right
  refine ⟨S,complex,?_,?_⟩
  · apply incidence_dimension_over_tail (d:=5) (e:=0) S ⟨_,complex⟩ _ determinantMatrix_rankOneDimension
    · exact fun _ h ↦ Nat.le_of_lt_succ h.1
    intro h
    apply dimAtMost_subset (T:={0}) _ (dimAtMost_zero_of_finite (Set.finite_singleton _))
    intro a mem
    have eq := mem.2
    change determinantJointFrequency k (Fin.append a h)=0 at eq
    rw [determinantJointFrequency_append] at eq
    exact (ternaryMatrixFrame k).injective (eq.trans (map_zero _).symm)
  · rintro h a ⟨rk,zero⟩
    change (determinantJointShift k _).rank<2 ∧ determinantJointFrequency k _=0
    simp only [determinantJointShift_point,determinantJointFrequency_point,rk,zero]
    decide

end DimensionGrowth
