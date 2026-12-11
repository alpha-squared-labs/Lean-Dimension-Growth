/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPlaneEquationReduction
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPlaneCurveDescent
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveComponents
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
import all DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistCurveInduction

/-! The curve input for `Claim.topDegreeTwists` is equivalent to the square-root estimate on
a single absolutely irreducible plane equation over the original field. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The constants depend only on the total degree. The phase is the second
coordinate, with finite geometric fibres over the full algebraic closure. -/
def TopTwistGroundPlaneEquation : Prop :=
  ∀ d : ℕ,∃ (C : ℝ) (p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
    ∀ P : Poly k 2,Irreducible (geometric P) → P.totalDegree≤d →
      planePhaseFinite (affinePlaneZeros (geometric P)) → planePhaseBound (affinePlaneZeros (geometric P)) C

theorem topTwist_geometricEquation_of_ground (ground : TopTwistGroundPlaneEquation) :
    TopTwistGeometricPlaneEquation := by
  intro d
  let z := 2+(d+1)+1
  obtain ⟨A,p,ap,main⟩ := ground d
  obtain ⟨E,ep,small⟩ := finiteConstructible_card (z+z+z*z) 2
  refine ⟨max A E,p,ap.trans_le (le_max_left ..),?_⟩
  intro k _ _ large P irr deg finite
  rcases topTwistPlaneCurveDescent P irr deg with ⟨G,ig,dg,same⟩ | ⟨Q,_,dq,proper,cover⟩
  · have eq : affinePlaneZeros (geometric G)=affinePlaneZeros P := Set.ext same
    intro ψ nt
    have best := main k large G ig dg (eq ▸ finite) ψ nt
    rw [eq] at best
    exact best.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _))
  let S := affinePlaneZeros P ∩ affinePlaneZeros Q
  have actual (x : Vec k 2) : geomGrid (affinePlaneZeros P) x ↔ geomGrid S x :=
    ⟨fun h ↦ ⟨h,cover x h⟩,fun h ↦ h.1⟩
  have cx : complexity S (z+z+z*z) := (affinePlaneZeros_complexity deg).inter (affinePlaneZeros_complexity dq)
  have bounded := small (Alg k) S cx (planeCurve_properCut_finite irr proper)
  intro ψ _
  have eq : topTwistMaskedSum (affinePlaneZeros P) (X (Fin.last 1)) ψ=
      topTwistMaskedSum S (X (Fin.last 1)) ψ := by
    unfold topTwistMaskedSum phaseSum
    apply Finset.sum_congr rfl
    intro x _
    simp only [Set.mem_ofPred_eq,actual]
  rw [eq]
  exact (topTwistMaskedSum_le_finite S _ ψ bounded.1).trans (bounded.2.trans
    ((le_max_right A E).trans (le_mul_of_one_le_right (by linarith [le_max_right A E]) (planePhase_sqrt_one k))))

theorem topTwist_finiteProjection_iff_groundEquation :
    TopTwistFiniteCurveProjection ↔ TopTwistGroundPlaneEquation := by
  rw [topTwist_finiteProjection_iff_plane]
  refine ⟨?_,fun ground ↦ topTwist_planeCurve_of_geometricEquation (topTwist_geometricEquation_of_ground ground)⟩
  intro plane d
  let z := 2+(d+1)+1
  obtain ⟨A,p,ap,main⟩ := plane z
  obtain ⟨E,ep,small⟩ := finiteConstructible_card z 2
  refine ⟨max A E,p,ap.trans_le (le_max_left ..),?_⟩
  intro k _ _ large P irr deg finite
  let Z := affinePlaneZeros (geometric P)
  have dg : (geometric P).totalDegree≤d := by
    simpa only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using deg
  have cx : complexity Z z := affinePlaneZeros_complexity dg
  have stable : topTwistGroundMask Z := by
    intro σ x
    change eval _ (geometric P)=0 ↔ eval x (geometric P)=0
    rw [eval_geometric_conjugate,map_eq_zero_iff _ σ.injective]
  by_cases dim : affineDim Z=1
  · intro ψ nt
    exact (main k large Z cx stable dim finite ψ nt).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _))
  have cap : affineDim Z≤1 := affineDim_le_of_dimAtMost (hypersurface_dimAtMost (d:=1) irr.ne_zero)
  have few := small (Alg k) Z cx (fourPolar_finite_of_dimZero Z
    (dropDimension Z (d:=0) (by simpa using cap) (by simpa using dim)))
  intro ψ _
  exact (topTwistMaskedSum_le_finite Z _ ψ few.1).trans (few.2.trans
    ((le_max_right A E).trans (le_mul_of_one_le_right (by linarith [le_max_right A E]) (planePhase_sqrt_one k))))

theorem topDegreeTwists_of_groundPlaneEquation (ground : TopTwistGroundPlaneEquation) : Claim.topDegreeTwists :=
  topDegreeTwists_of_finiteCurveProjection (topTwist_finiteProjection_iff_groundEquation.mpr ground)

end DimensionGrowth
