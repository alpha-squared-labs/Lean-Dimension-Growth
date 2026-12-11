/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.BoundaryRootLifts
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.SpaceCurveBoxCount

/-! When the geometric boundary has a single point, every root of the
projected infinity polynomial in the affine root chart is rational.
Multiplicities are counted by splitting the polynomial over the ground field. -/

public noncomputable section
open Polynomial
namespace DimensionGrowth

theorem projectedInfinity_splits_of_subsingleton {K : Type} [Field K] [CharZero K]
    (I : Ideal (Poly K 4)) (hi : IsProjectiveIdeal I) (geom : primeGeometric I)
    (u : ℤ × ℤ) (G : Poly K 3) (proj : projectionGeometry I (boundaryCentreMatrix u) G)
    (single : (spaceCurveBoundary (I.map (MvPolynomial.map (algebraMap K (Alg K))))).Subsingleton) :
    (projectedInfinityPolynomial G).Splits := by
  let E := Alg K
  let ι := algebraMap K E
  let J := I.map (MvPolynomial.map ι)
  let p := projectedInfinityPolynomial G
  apply (IsAlgClosed.splits (p.map ι)).of_splits_algebraMap
  have lift (x : E) (hx : x ∈ p.rootSet E) :
      ∃ v ∈ spaceCurveBoundary J, ∃ s : Eˣ, projectedBoundaryPair u v.rep = (s:E) • ![x,1] := by
    have hit : Fin.cons (0:E) ![x,1] ∈ intMap (boundaryCentreMatrix u) '' MvPolynomial.zeroLocus E I := by
      rw [proj.2.1]
      change MvPolynomial.eval ![0,x,1] (MvPolynomial.map ι G) = 0
      rw [MvPolynomial.eval_map]
      apply (projectedInfinity_root G x).mp
      change (p.map ι).eval x = 0
      rw [eval_map_algebraMap]
      exact (mem_rootSet.mp hx).2
    obtain ⟨z,hz,im⟩ := hit
    obtain ⟨v,hv,s,_,image⟩ := boundaryLift_projectivePoint J (projectiveIdeal_geometric_extension I hi geom) u z
      ((zeroLocus_extend_coefficients (E := E) I) ▸ hz) (fun zero ↦ one_ne_zero (congrFun zero 1)) im
    exact ⟨v,hv,s,image⟩
  have unique (x y : E) (hx : x ∈ p.rootSet E) (hy : y ∈ p.rootSet E) : x = y := by
    obtain ⟨v,hv,s,hs⟩ := lift x hx
    obtain ⟨w,hw,t,ht⟩ := lift y hy
    have eq := hs.symm.trans (single hv hw ▸ ht)
    have same : (s:E) = (t:E) := by simpa using congrFun eq 1
    exact mul_left_cancel₀ s.ne_zero (by simpa [← same] using congrFun eq 0)
  intro x hx
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed ..).mpr
  intro σ
  apply unique _ _ _ hx
  rw [mem_rootSet_of_ne (mem_rootSet.mp hx).1,aeval_algHom_apply,(mem_rootSet.mp hx).2,map_zero]

end DimensionGrowth
