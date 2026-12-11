/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryCentreRanks
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryCubeOnBase
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FixedFamilies.FixedFamilyInduction
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilEffectivePresentation
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.IndependentSixfolds
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldRemainingModels
import Mathlib.Algebra.MvPolynomial.Funext

/-! Five independent ternary quadratic outputs in all original coordinates
and at all coefficient heights over the ground number field. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- A fixed surjective quotient with exactly the required number of effective
variables keeps both the output system and any condition on that system. -/
theorem geomNormal_iff_of_fullEffectiveQuotient {K : Type} [Field K] [CharZero K] {n t f : ℕ}
    (cond : NormalForms (Alg K) t f → Prop) (F : Poly K n) (G : Poly K (f+t))
    (L : Vec K n →ₗ[K] Vec K (f+t)) (onto : Function.Surjective L)
    (values : ∀ x, eval x F=eval (L x) G) (full : effective G=f+t) :
    geomNormal F t f cond ↔ geomNormal G t f cond := by
  let k := Alg K
  let Q := (L.toMatrix'.map (algebraMap K k)).mulVecLin
  have ground : F = linearPullback L G := MvPolynomial.funext fun x ↦
    (values x).trans (eval_linearPullback L x G).symm
  have geom : geometric F = linearPullback Q (geometric G) := ground ▸ linearPullback_baseChange _ L G
  have size : finrank k (Vec k f × Vec k t) = f+t := by simp [finrank_prod]
  apply exists_congr
  intro M
  exact and_congr_left fun _ ↦ presents_effectiveQuotient_iff size Q (geometricQuotient_surjective L onto)
    (fun x ↦ geom ▸ eval_linearPullback Q x (geometric G)) ((effective_baseChange G).trans full) _

/-- A geometric normal presentation with its full number of effective
variables passes in both directions through a ground-field effective quotient.
The condition is tested on the very same geometric output system. -/
theorem geomNormal_effectivePresentation {K : Type} [Field K] [CharZero K] {n t f : ℕ}
    (cond : NormalForms (Alg K) t f → Prop) (F : Poly K n) :
    (effective F = f+t ∧ geomNormal F t f cond) ↔ ∃ G : Poly K (f+t),
      (effective G = f+t ∧ geomNormal G t f cond) ∧ presents F (fun x ↦ eval x G) := by
  have transfer := geomNormal_iff_of_fullEffectiveQuotient cond F
  constructor
  · rintro ⟨rank,model⟩
    obtain ⟨G,L,onto,values⟩ := effective_presentation F rank
    have full := (surjectiveQuotient_effective L onto values).symm.trans rank
    exact ⟨G,⟨full,(transfer G L onto values full).mp model⟩,L,onto,values⟩
  · rintro ⟨G,⟨full,model⟩,L,onto,values⟩
    exact ⟨(surjectiveQuotient_effective L onto values).trans full,(transfer G L onto values full).mpr model⟩

/-- A short-free estimate below the strong cutoff for the nonpure rank-one
centre suffices for all five-output models, with arbitrary original vertex.
Each short-vertex quotient continues to present the same eight-variable cubic. -/
theorem fiveTernary_allHeights_of_nonpure (seven : Claim.cubicSevenfolds) (small : Claim.basesThroughFive)
    (known : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), withEpsilon K n (fun F _ ↦
      geomNormal F 3 5 ternaryFullRankCentre ∨ geomNormal F 3 5 (ternaryProjectionRank 2) ∨
        geomNormal F 3 5 ternarySquareBaseZero))
    (nonpure : ∀ (n : ℕ), 10 ≤ n → ∀ (K : Type) [Field K] [NumberField K], withEpsilon K n (fun F B ↦
      effective F = 8 ∧ shortFree F B ∧ coeffHeight F < B^(19/25:ℝ) ∧
        geomNormal F 3 5 (ternaryProjectionRank 1) ∧ ¬geomNormal F 3 5 ternarySquareBaseZero))
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    withEpsilon K n (fun F _ ↦ geomNormal F 3 5 (fun _ ↦ True)) := by
  by_cases below : n < 8
  · exact (small K n).monoFamily fun F _ _ _ ↦ (effective_le_variables F).trans (by omega)
  by_cases eight : n = 8
  · subst n
    have start : withEpsilon K 8 (fun _ _ ↦ True) := fun ε pos ↦
      cubicEstimate_of_variety (d:=6) (cubicSixfolds_proved K 7 ε pos)
    exact start.monoFamily fun _ _ _ _ ↦ trivial
  obtain ⟨a,rfl⟩ : ∃ a, n = 8+a := ⟨n-8,by omega⟩
  let P (G : Poly K 8) := effective G = 8 ∧ geomNormal G 3 5 (fun _ ↦ True)
  have start : withEpsilon K 9 (fun _ _ ↦ True) := fun ε pos ↦
    cubicEstimate_of_variety (d:=7) (seven K 8 ε pos)
  have lift := fixedFamilyInduction K 8 1 P (by decide) (start.monoFamily fun _ _ _ _ ↦ trivial)
  have successors (j : ℕ) (hj : 1 ≤ j) : ∃ M > (0:ℝ), withEpsilon K (8+j+1) (fun F B ↦
      (∃ G : Poly K 8, P G ∧ presents F (fun x ↦ eval x G)) ∧ shortFree F (M*B)) := by
    let N := 8+j+1
    have large : 10 ≤ N := by dsimp only [N]; omega
    refine ⟨1,zero_lt_one,((strongCoefficientCutoff_proved K N).union
      ((known K N).union (nonpure N large K))).monoFamily ?_⟩
    rintro F B _ ⟨present,free⟩
    by_cases high : B^(19/25:ℝ) ≤ coeffHeight F
    · exact Or.inl ⟨by omega,high⟩
    obtain ⟨rank,M,model,_⟩ := (geomNormal_effectivePresentation (t:=3) (f:=5) (fun _ ↦ True) F).mpr present
    right
    rcases fiveTernary_centreRank_cases M with low | mid | full
    · by_cases zero : geomNormal F 3 5 ternarySquareBaseZero
      · exact Or.inl (Or.inr (Or.inr zero))
      exact Or.inr ⟨rank,by simpa only [one_mul] using free,lt_of_not_ge high,⟨M,model,low⟩,zero⟩
    · exact Or.inl (Or.inr (Or.inl ⟨M,model,mid⟩))
    · exact Or.inl (Or.inl ⟨M,model,full⟩)
  apply ((small K (8+a)).union (lift successors a (by omega))).monoFamily
  intro F _ _ model
  by_cases low : effective F ≤ 7
  · exact Or.inl low
  have upper := sevenfoldResidualModel_effective_le_eight (Or.inr model)
  exact Or.inr ((geomNormal_effectivePresentation (t:=3) (f:=5) (fun _ ↦ True) F).mp ⟨by omega,model⟩)

end DimensionGrowth
