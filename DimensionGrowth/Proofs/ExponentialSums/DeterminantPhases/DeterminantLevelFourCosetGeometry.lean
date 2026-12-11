/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantLevelFourWitness
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! A single proper hypersurface in the sixteen original geometric
coordinates contains all frequency lines on which the level-four
polynomial vanishes identically. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

theorem determinantLevelFour_cosetGeometry :
    ∃ b, ∀ (k : Type) [Field k] [Infinite k] [NeZero (3:k)]
      (V : Vec k 8 →ₗ[k] Mat k 3) (N : Mat k 3) (L : Mat k 3 →ₗ[k] Vec k 8)
      (R : Vec k 8 →ₗ[k] Mat k 3), Function.Injective V → N≠0 → (∀ h, (N*V h).trace=0) →
      (∀ w, L (R w)=w) → L.ker=k ∙ N →
      ∃ S : Set (Vec k (8+8)), complexity S b ∧ codimAtLeast S 1 ∧
        ∀ (z : Vec k (8+8)) (A : Mat k 3), z∉S → L A=back z →
          ∃ t : k, determinantLevelFourMask (V (front z)) (A+t • N)≠0 := by
  obtain ⟨D,bound⟩ := determinantLevelFourMask_degree
  refine ⟨(8+8)+(D+1)+1,?_⟩
  intro k _ _ _ V N L R inj nz orth right kernel
  obtain ⟨h₀,A₀,good⟩ := determinantLevelFour_nonzeroWitness V inj N nz orth
  let K := A₀-R (L A₀)
  have killed : L K=0 := by simp only [K,map_sub,right,sub_self]
  let first : Vec k (8+8) →ₗ[k] Vec k 8 := LinearMap.pi fun i ↦ LinearMap.proj (i.castAdd 8)
  let last : Vec k (8+8) →ₗ[k] Vec k 8 := LinearMap.pi fun i ↦ LinearMap.proj (i.natAdd 8)
  let H := determinantLinearMatrix (V.comp first)
  let B := determinantLinearMatrix (R.comp last)+K.map (C : k →+* Poly k (8+8))
  let P := determinantLevelFourMask H B
  have degree : P.totalDegree≤D := by
    apply bound k (8+8) H B (determinantLinearMatrix_degree _)
    intro i j
    apply (totalDegree_add ..).trans (max_le (determinantLinearMatrix_degree _ i j) ?_)
    simp [Matrix.map_apply]
  have val (z : Vec k (8+8)) : eval z P=determinantLevelFourMask (V (front z)) (R (back z)+K) := by
    rw [show P=determinantLevelFourMask H B from rfl,determinantLevelFourMask_map,
      show H.map (eval z)=V (front z) from determinantLinearMatrix_eval _ z]
    congr 1
    ext i j
    change eval z (determinantLinearMatrix (R.comp last) i j+C (K i j))=R (back z) i j+K i j
    rw [map_add,eval_C]
    exact congrArg (·+K i j) (congrFun (congrFun (determinantLinearMatrix_eval (R.comp last) z) i) j)
  have proper : P≠0 := by
    intro zero
    have atGood := val (Fin.append h₀ (L A₀))
    rw [show front (Fin.append h₀ (L A₀))=h₀ from funext fun i ↦ Fin.append_left ..,
      show back (Fin.append h₀ (L A₀))=L A₀ from funext fun i ↦ Fin.append_right ..,
      show R (L A₀)+K=A₀ by dsimp [K]; abel,zero,map_zero] at atGood
    exact good atGood.symm
  let S := {z | eval z P=0}
  let chart : Chart k (8+8) := ⟨[P],[]⟩
  have cb : chart.bounded (D+1) := by simp [Chart.bounded,chart,degree.trans (Nat.le_succ D)]
  have complexityBound : complexity S ((8+8)+(D+1)+1) := by
    simpa [chart,Chart.carrier,S] using Chart.complexity_carrier cb
  have dimension : dimAtMost S 15 := hypersurface_dimAtMost (d:=15) proper
  refine ⟨S,complexityBound,Or.inr ⟨by decide,affineDim_le_of_dimAtMost dimension⟩,?_⟩
  intro z A outside frequency
  have mem : R (back z)+K-A∈L.ker := by
    change L (R (back z)+K-A)=0
    rw [map_sub,map_add,right,killed,add_zero,frequency,sub_self]
  rw [kernel] at mem
  obtain ⟨t,along⟩ := Submodule.mem_span_singleton.mp mem
  have offset : A+t • N=R (back z)+K := by rw [along]; abel
  refine ⟨t,?_⟩
  rw [offset,←val z]
  exact outside

end DimensionGrowth
