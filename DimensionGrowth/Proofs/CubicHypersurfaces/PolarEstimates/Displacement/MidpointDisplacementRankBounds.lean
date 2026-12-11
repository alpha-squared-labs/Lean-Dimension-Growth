/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarKernelSections
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointOffCubicDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarInfinityDirections
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicGradientLevels
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointEndpointChart

/-! The remaining upper bounds for the homogenized midpoint
intersection at a displacement of rank at least two, in the
characteristic of the geometric residue field. -/

public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
  {n b : ℕ} {F : Poly k n}

/-- A dimension bound for the Hessian kernel on the cubic controls
both the homogeneous polar cone at infinity and the affine chart
of singular midpoints. The other endpoint strata have dimension
at most b+2 before homogenization. -/
theorem midpointSingular_bounds_of_kernelCut (hom : F.IsHomogeneous 3)
    (size : dimAtMost (singularCone F) (b+1:ℕ)) (h : Vec k n) {d : ℕ} (room : b+2≤d)
    (kernel : dimAtMost {x ∈ (hessian F h).mulVecLin.ker | eval x F=0} d) :
    dimAtMost (polarInfinity F h) d ∧
      dimAtMost {x | Fin.append (x+(2:k)⁻¹ • h) (1 : Vec k 1) ∈ singularCI (midpoint F h)} d := by
  let D := (hessian F h).mulVecLin.ker
  let K := {x ∈ D | eval x F=0}
  have sing := affineDim_le_of_dimAtMost size
  have singD : dimAtMost (singularCone F) d := dimAtMost_of_affineDim_le _ (sing.trans
    (by exact_mod_cast (show b+1≤d by omega)))
  have plus : affineDim (singularCone F)+1≤↑d :=
    (add_le_add_left sing 1).trans (by exact_mod_cast room)
  constructor
  · let P := {x | ∃ c : k,c≠0 ∧ hessian F h *ᵥ x=c • gradientAt F x}
    have prop : dimAtMost P d := dimAtMost_of_affineDim_le _
      ((proportionalCubicGradients_dimension hom h).trans plus)
    apply dimAtMost_subset (T:=singularCone F ∪ (P ∪ K)) _ (dimAtMost_union singD (dimAtMost_union prop kernel))
    intro x hx
    by_cases old : x∈singularCone F
    · exact Or.inl old
    obtain ⟨on,_,c,eq⟩ := polarInfinity_scalar hom hx old
    have pair := (cubicHessian_mul_swap hom h x).trans eq
    by_cases zero : c=0
    · exact Or.inr (Or.inr ⟨by change hessian F h *ᵥ x=0; simpa only [zero,zero_smul] using pair,on⟩)
    · exact Or.inr (Or.inl ⟨c,zero,pair⟩)
  · have other : dimAtMost (unequalGradientEndpoints F h) d := by
      apply dimAtMost_of_affineDim_le
      by_cases zero : gradientAt F h=0
      · exact (unequalGradientEndpoints_singular_dimension hom h zero).trans plus
      · exact (unequalGradientEndpoints_le_gaussDirection hom h zero).trans
          ((cubicGaussDirection_dimension hom _).trans plus)
    apply dimAtMost_subset _ (dimAtMost_union singD (dimAtMost_union (midpointTranslated_dimension _ h singD)
      (dimAtMost_union (midpointTranslated_dimension K ((2:k)⁻¹ • h) kernel) other)))
    intro x hx
    obtain ⟨onX,onZ,sx|sz|⟨a,nz,pair⟩⟩ := midpointSingularChart_endpoints hom h x hx
    · exact Or.inl ⟨onX,fun i ↦ congrFun sx i⟩
    · exact Or.inr (Or.inl ⟨onZ,fun i ↦ congrFun sz i⟩)
    by_cases one : a=1
    · obtain ⟨on,ker⟩ := cubicEndpoint_equalMidpoint hom onX onZ (by simpa [one] using pair)
      exact Or.inr (Or.inr (Or.inl ⟨ker,on⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨onX,onZ,a,nz,one,pair⟩))

/-- On all displacements of rank at least two the polar cone has
dimension at most b+3 and the full midpoint singular cone at most b+4.
Reaching b+4 requires a singular displacement or rank two on the cubic.
These are the two supports of the fourth row of the polar pencil estimates in singular codimension four. -/
theorem midpointSingular_rankTwoRows (hom : F.IsHomogeneous 3) (ambient : n=b+6)
    (size : dimAtMost (singularCone F) (b+1:ℕ)) (h : Vec k n) (rank : 2≤(hessian F h).rank) :
    dimAtMost (polarInfinity F h) (b+3:ℕ) ∧ dimAtMost (singularCI (midpoint F h)) (b+4:ℕ) ∧
      (↑(b+4) ≤ affineDim (singularCI (midpoint F h)) →
        h∈fourPolarGeometricSets F b 3 ∨ (eval h F=0 ∧ (hessian F h).rank=2)) := by
  obtain ⟨kernel,smaller⟩ := fourPolar_hessianKernelCuts hom ambient size h rank
  obtain ⟨inf,chart⟩ := midpointSingular_bounds_of_kernelCut hom size h (d:=b+3) (by omega) kernel
  have increase {m d : ℕ} (S : Set (Vec k m)) (s : dimAtMost S d) : dimAtMost S (d+1:ℕ) :=
    dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost s).trans (by exact_mod_cast Nat.le_succ d))
  refine ⟨inf,midpointSingular_dimension_of_charts hom h (increase _ inf) chart,?_⟩
  intro large
  have on : eval h F=0 := by
    by_contra off
    have bound := large.trans (midpointSingular_offCubic_dimension hom size h off)
    rcases le_max_iff.mp bound with infLarge | impossible
    · have : b+4≤b+3 := by exact_mod_cast infLarge.trans (affineDim_le_of_dimAtMost inf)
      omega
    · have : b+4≤b+1 := by exact_mod_cast impossible
      omega
  by_cases singular : gradientAt F h=0
  · exact Or.inl ⟨on,fun i ↦ congrFun singular i⟩
  right
  refine ⟨on,?_⟩
  by_contra neq
  obtain ⟨atInfinity,finite⟩ := midpointSingular_bounds_of_kernelCut hom size h (d:=b+2) le_rfl
    (smaller on singular (by omega))
  have bound := affineDim_le_of_dimAtMost (midpointSingular_dimension_of_charts hom h (increase _ atInfinity) finite)
  have : b+4≤b+3 := by exact_mod_cast large.trans bound
  omega

end DimensionGrowth
