/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointExceptionalDirections
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarDisplacementStrata
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicGaussMinimalImage
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicPhase
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointEndpointChart

/-! At a displacement off the cubic, a singular affine midpoint has
a singular endpoint lying on a nonzero linear level. Only the polar
intersection at infinity can account for the first two jumps. -/

public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2 : k)] [NeZero (3 : k)]
  {n b : ℕ} {F : Poly k n}

omit [IsAlgClosed k] in
/-- On the original singular cone, imposing that the other endpoint
is on the cubic at a displacement h cuts out the level -F(h) of the
linear functional defined by its gradient. -/
theorem singularEndpoint_linearLevel (hom : F.IsHomogeneous 3) (x h : Vec k n)
    (sing : x ∈ singularCone F) (other : eval (x+h) F = 0) :
    x ⬝ᵥ gradientAt F h = -eval h F := by
  have expansion := cubicResidue_addPolars hom x h
  rw [other,sing.1,eval_polar_eq_dot_gradient,eval_polar_eq_dot_gradient,
    show gradientAt F x=0 from funext sing.2] at expansion
  change 0 = 0 + eval h F + h ⬝ᵥ 0 + x ⬝ᵥ gradientAt F h at expansion
  rw [dotProduct_zero] at expansion
  linear_combination -expansion

/-- The nonzero level removes one dimension on every component of
the singular cone, including when that cone is reducible. -/
theorem singularEndpoint_offCubic_dimension (hom : F.IsHomogeneous 3)
    (size : dimAtMost (singularCone F) (b+1:ℕ)) (h : Vec k n) (off : eval h F ≠ 0) :
    dimAtMost {x ∈ singularCone F | eval (x+h) F = 0} b := by
  let l := dotProductEquiv k (Fin n) (gradientAt F h)
  let L := functionalPolynomial l
  have value (x : Vec k n) : eval x L = x ⬝ᵥ gradientAt F h :=
    (eval_functionalPolynomial l x).trans (dotProduct_comm (gradientAt F h) x)
  have scale (t : k) (_ : t≠0) (x : Vec k n) (hx : x∈singularCone F) : t • x∈singularCone F := by
    refine ⟨by rw [hom.eval_smul,hx.1,mul_zero],fun i ↦ ?_⟩
    rw [(show (pderiv i F).IsHomogeneous 2 from hom.pderiv).eval_smul,hx.2 i,mul_zero]
  apply dimAtMost_subset (T:={x ∈ singularCone F | eval x L = -eval h F}) _
    (scalarStable_nonzeroLevel_dimension size scale L _ (by
      rw [value,zero_dotProduct]
      exact (neg_ne_zero.mpr off).symm))
  rintro x ⟨hx,other⟩
  exact ⟨hx,(value x).trans (singularEndpoint_linearLevel hom x h hx other)⟩

/-- For F(h) nonzero both smooth endpoints are impossible. The affine
midpoint chart is covered by the two proper singular-endpoint levels,
one in the original coordinates and one translated back by h. -/
theorem midpointSingularChart_offCubic (hom : F.IsHomogeneous 3)
    (size : dimAtMost (singularCone F) (b+1:ℕ)) (h : Vec k n) (off : eval h F ≠ 0) :
    dimAtMost {x | Fin.append (x+(2:k)⁻¹ • h) (1 : Vec k 1) ∈ singularCI (midpoint F h)} b := by
  let T := {z ∈ singularCone F | eval (z+(-h)) F = 0}
  have back : eval (-h) F ≠ 0 := by
    rw [←neg_one_smul k h,hom.eval_smul]
    exact mul_ne_zero (pow_ne_zero _ (by simp)) off
  have dimT : dimAtMost T b := singularEndpoint_offCubic_dimension hom size (-h) back
  apply dimAtMost_subset _ (dimAtMost_union (singularEndpoint_offCubic_dimension hom size h off)
    (midpointTranslated_dimension T h dimT))
  intro x hx
  obtain ⟨onX,onZ,sx|sz|⟨a,nz,pair⟩⟩ := midpointSingularChart_endpoints hom h x hx
  · exact Or.inl ⟨⟨onX,fun i ↦ congrFun sx i⟩,onZ⟩
  · exact Or.inr ⟨⟨onZ,fun i ↦ congrFun sz i⟩,by simpa using onX⟩
  · exact (off (cubicEndpoint_displacement hom onX onZ nz pair).1).elim

/-- For an off-cubic displacement the affine cone of singular
midpoints is at most the larger of the polar dimension at infinity
and b+1. Homogenizing the endpoint chart costs exactly one parameter. -/
theorem midpointSingular_offCubic_dimension (hom : F.IsHomogeneous 3)
    (size : dimAtMost (singularCone F) (b+1:ℕ)) (h : Vec k n) (off : eval h F ≠ 0) :
    affineDim (singularCI (midpoint F h)) ≤ max (affineDim (polarInfinity F h)) ↑(b+1) := by
  let Z := polarInfinity F h
  have chart := midpointSingularChart_offCubic hom size h off
  rcases dimAtMost_of_affineDim_le Z ((affineDim_mono (Set.subset_univ Z)).trans_eq (affineDim_univ n)) with
    empty | ⟨e,dim,_⟩
  · exact (affineDim_le_of_dimAtMost (midpointSingular_dimension_of_charts hom h (Or.inl empty) chart)).trans
      (le_max_right ..)
  · let d := max b (e-1)
    have old : dimAtMost Z (d+1:ℕ) := Or.inr ⟨e,dim,by dsimp [d]; omega⟩
    have newChart := dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost chart).trans
      (show (b : WithBot ℕ∞) ≤ ↑d by exact_mod_cast le_max_left b (e-1)))
    have full := affineDim_le_of_dimAtMost (midpointSingular_dimension_of_charts hom h old newChart)
    change _ ≤ max (affineDim Z) _
    rw [dim]
    apply full.trans
    apply le_max_iff.mpr
    rcases le_max_iff.mp (show d+1≤max e (b+1) by dsimp [d]; omega) with small | small
    · left; exact_mod_cast small
    · right; exact_mod_cast small

/-- The first two jumps in the four-polar displacement table. The
second one on the cubic is exactly the arithmetic exceptional set T. -/
theorem midpointSingular_geometricRows (hom : F.IsHomogeneous 3)
    (size : dimAtMost (singularCone F) (b+1:ℕ)) (h : Vec k n) :
    (↑(b+2) ≤ affineDim (singularCI (midpoint F h)) → h∈fourPolarGeometricSets F b 1) ∧
    (↑(b+3) ≤ affineDim (singularCI (midpoint F h)) →
      h∈fourPolarGeometricSets F b 2 ∨ h∈exceptionalT F b) := by
  by_cases on : eval h F=0
  · exact ⟨fun _ ↦ Or.inl on,fun jump ↦ Or.inr ⟨on,jump⟩⟩
  have dim := midpointSingular_offCubic_dimension hom size h on
  have jump (d : ℕ) (big : b+1<d) (full : ↑d ≤ affineDim (singularCI (midpoint F h))) :
      ↑d ≤ affineDim (polarInfinity F h) :=
    (le_max_iff.mp (full.trans dim)).resolve_right
      (by exact_mod_cast (Nat.not_le_of_lt big))
  exact ⟨fun full ↦ Or.inr (jump _ (by omega) full),fun full ↦ Or.inl (jump _ (by omega) full)⟩

end DimensionGrowth
