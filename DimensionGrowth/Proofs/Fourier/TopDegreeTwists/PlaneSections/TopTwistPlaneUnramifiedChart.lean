/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistGroundPlaneEquation
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! Removing the singular and ramified points for the specified second
coordinate costs a bounded number of points of a plane curve. -/
@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

private theorem absent_of_zero_partial {K : Type} [Field K] {n : ℕ} (G : Poly K n) (i : Fin n)
    (large : G.totalDegree<ringChar K) (zero : pderiv i G=0) : i∉G.vars := by
  intro inside
  obtain ⟨m,hm,hit⟩ := (mem_vars_iff_mem_support i).mp inside
  have nz := Finsupp.mem_support_iff.mp hit
  obtain ⟨b,eq⟩ := le_iff_exists_add.mp (Finsupp.single_le_iff.mpr (show 1≤m i by omega))
  have size := ((monomial_le_degreeOf i hm).trans (degreeOf_le_totalDegree G i)).trans_lt large
  have val : m i=b i+1 := by rw [eq];simp [add_comm]
  have cast : (m i : K)≠0 := fun z ↦ nz (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff K (ringChar K) _).mp z) size)
  have coeff : (pderiv i G).coeff b≠0 := by
    rw [coeff_pderiv,add_comm b,←eq]
    exact mul_ne_zero (mem_support_iff.mp hm) (by simpa [val] using cast)
  exact coeff (by simp [zero])

theorem planeCurve_projection_partial {K : Type} [Field K] [Infinite K] (G : Poly K 2)
    (large : G.totalDegree<ringChar K) (finite : planePhaseFinite (affinePlaneZeros G))
    (existsPoint : (affinePlaneZeros G).Nonempty) : pderiv 0 G≠0 := by
  intro zero
  have absent := absent_of_zero_partial G 0 large zero
  obtain ⟨x,hx⟩ := existsPoint
  let line (a : K) : Vec K 2 := ![a,x (Fin.last 1)]
  apply (Set.infinite_range_of_injective (show Function.Injective line from fun a b eq ↦ congrFun eq 0))
  apply (finite (x (Fin.last 1))).subset
  rintro _ ⟨a,rfl⟩
  refine ⟨?_,rfl⟩
  change eval (line a) G=0
  refine Eq.trans ?_ hx
  apply eval₂Hom_congr' rfl _ rfl
  intro j mem _
  fin_cases j
  · exact (absent mem).elim
  rfl

def planeCurveRegularChart {K : Type} [Field K] (G : Poly K 2) : Set (Vec K 2) :=
  affinePlaneZeros G \ affinePlaneZeros (pderiv 0 G)

/-- The estimate on the locus where the first partial derivative is nonzero.
There the curve is smooth and the second coordinate is unramified. -/
def TopTwistRegularPlaneEquation : Prop :=
  ∀ d : ℕ,∃ (C : ℝ) (p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
    ∀ P : Poly k 2,Irreducible (geometric P) → P.totalDegree≤d →
      planePhaseFinite (affinePlaneZeros (geometric P)) →
      planePhaseBound (planeCurveRegularChart (geometric P)) C

private theorem plane_regular_error (d : ℕ) : ∃ E≥(1:ℝ),∀ (k : Type) [Field k] [Fintype k],
    d<ringChar k → ∀ G : Poly (Alg k) 2,Irreducible G → G.totalDegree≤d →
      planePhaseFinite (affinePlaneZeros G) → ∀ ψ : AddChar k ℂ,
      ‖topTwistMaskedSum (affinePlaneZeros G) (X (Fin.last 1)) ψ-
        topTwistMaskedSum (planeCurveRegularChart G) (X (Fin.last 1)) ψ‖≤E := by
  let z := 2+(d+1)+1
  obtain ⟨E,ep,count⟩ := finiteConstructible_card (z+z+z*z) 2
  refine ⟨E,ep,?_⟩
  intro k _ _ large G irr deg finite ψ
  let Q := pderiv 0 G
  let V := affinePlaneZeros G ∩ affinePlaneZeros Q
  have sq : Q.totalDegree≤G.totalDegree-1 := totalDegree_pderiv_le 0 G
  have cx : complexity V (z+z+z*z) := (affinePlaneZeros_complexity deg).inter (affinePlaneZeros_complexity (d:=d) (by omega))
  have finiteV : V.Finite := by
    by_cases isempty : (affinePlaneZeros G).Nonempty
    · have nz : Q≠0 := planeCurve_projection_partial G (by rw [←Algebra.ringChar_eq k (Alg k)];omega) finite isempty
      have pos : 0<G.totalDegree := by
        by_contra! eq
        have const := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero eq)
        exact nz (by change pderiv 0 G=0;rw [const,pderiv_C])
      exact planeCurve_properCut_finite irr fun h ↦ by have := totalDegree_le_of_dvd_of_isDomain h nz;omega
    exact Set.finite_empty.subset fun _ hx ↦ (isempty ⟨_,hx.1⟩).elim
  have split := topTwistMaskedSum_partition (affinePlaneZeros G) (affinePlaneZeros Q) (X (Fin.last 1)) ψ
  change ‖_ - topTwistMaskedSum (affinePlaneZeros G \ affinePlaneZeros Q) _ ψ‖≤_
  rw [split,add_sub_cancel_right]
  exact (topTwistMaskedSum_le_finite V _ ψ finiteV).trans (count _ V cx finiteV).2

theorem topTwist_groundEquation_iff_regular : TopTwistGroundPlaneEquation ↔ TopTwistRegularPlaneEquation := by
  constructor <;> intro hyp d <;> obtain ⟨C,p,cp,main⟩ := hyp d <;> obtain ⟨E,ep,compare⟩ := plane_regular_error d <;>
    refine ⟨C+E,max p d,by linarith,?_⟩ <;> intro k _ _ large P irr deg finite ψ nt <;>
    have dg : (geometric P).totalDegree≤d := by simpa only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using deg
  all_goals
    have err := compare k ((le_max_right ..).trans_lt large) (geometric P) irr dg finite ψ
    have bound := main k ((le_max_left ..).trans_lt large) P irr deg finite ψ nt
    have absorb := mul_le_mul_of_nonneg_left (planePhase_sqrt_one k) (show 0≤E by linarith)
  · rw [norm_sub_rev] at err
    exact (norm_le_norm_add_norm_sub' ..).trans (by nlinarith [err,bound])
  · exact (norm_le_norm_add_norm_sub' ..).trans (by nlinarith [err,bound])

theorem topDegreeTwists_of_regularPlaneEquation (regular : TopTwistRegularPlaneEquation) : Claim.topDegreeTwists :=
  topDegreeTwists_of_groundPlaneEquation (topTwist_groundEquation_iff_regular.mpr regular)

end DimensionGrowth
