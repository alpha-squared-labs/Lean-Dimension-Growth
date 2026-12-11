/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryEndpoints
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.NonzeroCentreLevels
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.ZeroCentreEndpoint
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! The affine span of the displacement output and the balanced
frequency is contained in the closed image whenever the actual
five-output endpoint fibre has dimension two. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {f : ℕ}

private theorem smallCentre_of_imageEquation (M : NormalForms k 3 f) (large : 5 ≤ f)
    (p : Vec k 3) (v : Vec k f) (g : Poly k f) (onImage : ∀ x, eval (M.mapValue x) g = 0)
    (ng : aeval (centreOutputPolys v (M.mapValue p)) g ≠ 0) :
    dimAtMost (nonzeroCentreEndpointFiber M p v) 1 := by
  let G := aeval (centreOutputPolys v (M.mapValue p)) g
  have ev (a : Vec k 2) : eval a G = eval (centreOutput v (M.mapValue p) a) g := by
    change aeval (R := k) a (aeval _ g) = _
    rw [comp_aeval_apply, aeval_eq_eval]
    exact congrArg (fun z : Vec k f ↦ eval z g) (funext fun i ↦ centreOutput_eval _ _ i a)
  let A : Chart k 2 := ⟨[G], []⟩
  have dimA : dimAtMost A.carrier (1 : ℕ) := by
    simpa [A, Chart.carrier] using hypersurface_dimAtMost (F := G) (d := 1) (show G ≠ 0 from ng)
  let W (j : Fin f) := (centreLevelChart M p v j).meet (A.pullCoordinates (Fin.natAdd 3))
  have each (j) : dimAtMost (W j).carrier (1 : ℕ) := by
    apply endpointCentre_cut_dimension (d := 1) (e := 0) M p v j A dimA
    intro a _ nz
    exact dimAtMost_zero_of_finite ((fiveTernary_nonzeroFibre M large _ (fun eq ↦ nz (congrFun eq j))).1)
  apply dimAtMost_subset _ (dimAtMost_iUnion_fin _ each)
  intro z hz
  obtain ⟨j, hj⟩ := nonzeroCentre_mem_chart M p v hz
  have value : eval (back z) G = 0 := by
    rw [ev, ←show M.mapValue ((back z 0+back z 1) • front z + back z 1 • p) =
      centreOutput v (M.mapValue p) (back z) from twoEndpoint_clearedCentre M p v hz.1]
    exact onImage _
  have member : (back z : Vec k 2) ∈ A.carrier := by simpa [A, Chart.carrier] using value
  exact Set.mem_iUnion.mpr ⟨j, (Chart.meet_mem ..).mpr ⟨hj, (A.pullCoordinates_mem _ _).mpr member⟩⟩

private theorem prescribedCentreScalars (u a : k) :
    ∃ b r : k, -(b+r) = u ∧ -(b*r) = a := by
  let P := Polynomial.C (1 : k)*Polynomial.X^2 + Polynomial.C u*Polynomial.X + Polynomial.C (-a)
  have degree : P.degree = 2 := Polynomial.degree_quadratic one_ne_zero
  obtain ⟨b, root⟩ := IsAlgClosed.exists_root P (by rw [degree]; decide)
  have eq : b^2+u*b-a = 0 := by simpa [P, Polynomial.IsRoot, sub_eq_add_neg] using root
  refine ⟨b, -u-b, by ring, ?_⟩
  linear_combination eq

/-- On every two-dimensional endpoint fibre the entire plane of affine
linear combinations of v and H(p) lies in the Zariski closure of the
quadratic image. This includes the proportional and zero parameters. -/
theorem fiveTernary_twoEndpoint_outputLine (M : NormalForms k 3 f) (large : 5 ≤ f)
    (p : Vec k 3) (v : Vec k f) (dim : 2 ≤ affineDim (twoEndpointFiber M p v))
    (u a : k) : u • v + a • M.mapValue p ∈ zeroLocus k (vanishingIdeal k (Set.range M.mapValue)) := by
  rcases (zeroCentreEndpointFiber M p v).eq_empty_or_nonempty with empty | ⟨z, hz⟩
  · obtain ⟨b, r, sumEq, product⟩ := prescribedCentreScalars u a
    have centre : centreOutput v (M.mapValue p) ![b,r] = u • v + a • M.mapValue p := by
      simp only [centreOutput, Matrix.cons_val_zero, Matrix.cons_val_one,
        neg_add_rev, ←neg_smul, sumEq, product, add_comm]
    rw [← centre]
    intro g mem
    let G := aeval (centreOutputPolys v (M.mapValue p)) g
    have zero : G = 0 := by
      by_contra nz
      have small := smallCentre_of_imageEquation M large p v g (fun x ↦ mem (M.mapValue x) ⟨x, rfl⟩) nz
      rw [twoEndpointFiber_splitCentre, empty, Set.union_empty] at dim
      exact (by decide : ¬(2 : WithBot ℕ∞) ≤ 1) (dim.trans (affineDim_le_of_dimAtMost small))
    change eval _ g = 0
    have ev : eval ![b,r] G = eval (centreOutput v (M.mapValue p) ![b,r]) g := by
      change aeval (R := k) ![b,r] (aeval _ g) = _
      rw [comp_aeval_apply, aeval_eq_eval]
      exact congrArg (fun z : Vec k f ↦ eval z g) (funext fun i ↦ centreOutput_eval _ _ i _)
    rw [←ev, zero, map_zero]
  · let c := -(back z 0*back z 1/(back z 0+back z 1))
    have prop : v = c • M.mapValue p := zeroCentre_proportional M p v hz
    obtain ⟨s, square⟩ := IsAlgClosed.exists_pow_nat_eq (u*c+a) (by decide : 0 < 2)
    apply zeroLocus_vanishingIdeal_le
    refine ⟨s • p, ?_⟩
    rw [prop, smul_smul, ←add_smul, ←square]
    exact funext fun i ↦ (M.quadratic i).eval_smul s p

end DimensionGrowth
