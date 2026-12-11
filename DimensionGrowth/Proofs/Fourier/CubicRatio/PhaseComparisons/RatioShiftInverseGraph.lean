/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioRestrictedShiftImage
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.FlagFieldsOfDefinition
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry

/-! The inverse of a marked linear form on a ground displacement subspace.
Its graph has the dimension of that subspace as an upper bound. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem ratioShiftInverseGraph (n : ℕ) :
    ∃ b,∀ (k : Type) [Field k] (D : Submodule k (Vec k n)) (Y : Dual k (Vec k n)),
      ∃ U : Set (Vec (Alg k) (n+1)),complexity U b ∧ dimAtMost U (finrank k D) ∧
      ∀ h : Vec k n,h∈D → Y h≠0 → geomGrid U (Fin.snoc h (Y h)⁻¹) := by
  let a := (n+1)+(n+(n+1)+1)
  let b := (n+1)+2+1
  refine ⟨a+b+a*b,?_⟩
  intro k _ D Y
  let K := Alg k
  let ι := algebraMap k K
  let L := LinearMap.funLeft K K (Fin.castAdd 1 : Fin n → Fin (n+1))
  let P : Poly K (n+1) := X (Fin.last n)*rename (Fin.castAdd 1) (geometric (functionalPolynomial Y))-1
  let U : Chart K (n+1) := ⟨[P],[]⟩
  let Z := (L ⁻¹' (baseSpace D : Set _)) ∩ U.carrier
  have one : (geometric (functionalPolynomial Y)).totalDegree≤1 := ((functionalPolynomial_hom Y).map ι).totalDegree_le
  have degree : P.totalDegree≤2 := (totalDegree_sub ..).trans (max_le
    ((totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_X ..).le ((totalDegree_rename_le ..).trans one))) (by simp))
  have c := (complexity_linearPullback L (quadricZeroCentre_linearSpace_complexity (baseSpace D))).inter
    (Chart.complexity_carrier (b:=2) (by simp [U,Chart.bounded,degree]) : complexity U.carrier b)
  have cut (x : Vec K (n+1)) : x∈U.carrier ↔ x (Fin.last n)*eval (L x) (geometric (functionalPolynomial Y))=1 := by
    simp only [U,Chart.carrier,List.mem_singleton,List.not_mem_nil,forall_eq,IsEmpty.forall_iff,implies_true,and_true,
      P,map_sub,map_mul,eval_X,eval_rename,map_one,sub_eq_zero]
    rfl
  refine ⟨Z,c,?_,?_⟩
  · have small : dimAtMost (baseSpace D : Set (Vec K n)) (finrank k D) :=
      dimAtMost_of_affineDim_le _ (by rw [subspace_affineDim,baseSpace_finrank])
    have dim := incidence_dimension_over_head (a:=finrank k D) (d:=0) Z c _ small (fun _ hz ↦ hz.1) (fun x ↦ ?_)
    · simpa using dim
    apply dimAtMost_zero_of_finite
    apply Set.Subsingleton.finite
    intro u hu v hv
    have eq (w : Vec K 1) (hw : Fin.append x w∈Z) :
        w 0*eval x (geometric (functionalPolynomial Y))=1 := by
      have inside := (cut _).mp hw.2
      rw [show L (Fin.append x w)=x from funext (Fin.append_left x w),
        show (Fin.append x w) (Fin.last n)=w 0 from Fin.append_right x w 0] at inside
      exact inside
    have nu : eval x (geometric (functionalPolynomial Y))≠0 := by intro e;simpa [e] using eq u hu
    have z := mul_right_cancel₀ nu ((eq u hu).trans (eq v hv).symm)
    funext i
    simpa only [Subsingleton.elim i 0] using z
  · intro h hd ny
    let x := extendVec ι (Fin.snoc h (Y h)⁻¹)
    have pr : L x=extendVec ι h := funext fun i ↦ congrArg ι (Fin.snoc_castSucc ..)
    have hd' : extendVec ι h∈baseSpace D := by
      change h∈planeFieldPoints k (baseSpace D)
      rwa [show planeFieldPoints k (baseSpace D)=D from planeFieldPoints_extension D]
    refine ⟨(show L x∈baseSpace D from pr ▸ hd'),(cut x).mpr ?_⟩
    have lift : eval (extendVec ι h) (geometric (functionalPolynomial Y))=ι (eval h (functionalPolynomial Y)) :=
      (MvPolynomial.map_eval ι h (functionalPolynomial Y)).symm
    rw [pr,lift,eval_functionalPolynomial,
      show x (Fin.last n)=ι (Y h)⁻¹ from congrArg ι (Fin.snoc_last ..),← map_mul,inv_mul_cancel₀ ny,map_one]

end DimensionGrowth
