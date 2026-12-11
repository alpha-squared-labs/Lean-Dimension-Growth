/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilEffectivePresentation
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveWidthCount
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.Algebra.MvPolynomial.Funext

/-! Reduction of the moving-pencil count in eight effective variables to the intermediate
coefficient heights in ten and eleven original coordinates. The quotient is taken over the number
field even when the moving pencil is only geometrically presented. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- A geometric moving presentation passes through the actual full-rank
quotient in every characteristic, including at a residue prime. -/
theorem movingEight_geometric_quotient_iff {K : Type} [Field K] {n : ℕ} {F : Poly K n} {G : Poly K 8}
    (L : Vec K n →ₗ[K] Vec K 8) (onto : Function.Surjective L) (ground : F=linearPullback L G)
    (full : effective G=8) : movingEight (geometric F) ↔ movingEight (geometric G) := by
  let k := Alg K
  let Q := (L.toMatrix'.map (algebraMap K k)).mulVecLin
  have geom : geometric F = linearPullback Q (geometric G) := ground ▸ linearPullback_baseChange _ L G
  have size : finrank k ((Vec k 2 × Vec k 2) × ((Vec k 2 × k) × k)) = 8 := by
    simp [finrank_prod]
  unfold movingEight
  exact exists_congr fun P ↦ exists_congr fun b ↦ exists_congr fun H ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
    presents_effectiveQuotient_iff size Q (geometricQuotient_surjective L onto)
      (fun x ↦ geom ▸ eval_linearPullback Q x (geometric G)) ((effective_baseChange G).trans full) _

theorem movingEight_effectivePresentation {K : Type} [Field K] [CharZero K] {n : ℕ} (F : Poly K n) :
    (effective F = 8 ∧ movingEight (geometric F)) ↔ ∃ G : Poly K 8,
      (effective G = 8 ∧ movingEight (geometric G)) ∧ presents F (fun x ↦ eval x G) := by
  have transfer (G : Poly K 8) (L : Vec K n →ₗ[K] Vec K 8) (onto : Function.Surjective L)
      (values : ∀ x, eval x F=eval (L x) G) (full : effective G=8) :
      movingEight (geometric F) ↔ movingEight (geometric G) :=
    movingEight_geometric_quotient_iff L onto
      (MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback ..).symm) full
  constructor
  · rintro ⟨rank, model⟩
    obtain ⟨G,L,onto,values⟩ := effective_presentation F rank
    have full := (surjectiveQuotient_effective L onto values).symm.trans rank
    exact ⟨G,⟨full,(transfer G L onto values full).mp model⟩,L,onto,values⟩
  · rintro ⟨G,⟨rank,model⟩,L,onto,values⟩
    exact ⟨(surjectiveQuotient_effective L onto values).trans rank,(transfer G L onto values rank).mpr model⟩

/-- In ten or eleven original coordinates the vertex pays for the
eight-variable quotient up to height B^((n−8)/5). -/
theorem eightEffective_shortFree_lowerRange (K : Type) [Field K] [NumberField K]
    (n : ℕ) (lo : 10 ≤ n) (hi : n ≤ 11) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F = 8 ∧
      coeffHeight F ≤ B^(((n-8:ℕ):ℝ)/5) ∧ shortFree F (M*B)) := by
  have nonneg : 0 ≤ ((n-8:ℕ):ℝ) := Nat.cast_nonneg _
  have cap : ((n-8:ℕ):ℝ) ≤ 3 := by exact_mod_cast (show n-8 ≤ 3 by omega)
  exact effectiveQuotient_shortFree_atHeight boxesAndGrid_proved K n 7 (by decide) (by omega)
    (((n-8:ℕ):ℝ)/5) (by linarith) 4 5 (by norm_num) (by norm_num)
    (by norm_num; linarith) (by norm_num) (fun _ _ ↦ eightEffective_weightSplit)

/-- The full `Claim.movingEightModel` implication needs its moving-pencil estimate only in two
ambient dimensions and on a strict interval of original coefficient heights. -/
theorem movingEight_of_intermediateHeights (six : Claim.cubicSixfolds) (seven : Claim.cubicSevenfolds)
    (strong : Claim.strongCoefficientCutoff) (ind : Claim.fixedFamilyInduction)
    (count : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n → n ≤ 11 →
      ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F = 8 ∧ movingEight (geometric F) ∧
        B^(((n-8:ℕ):ℝ)/5) < coeffHeight F ∧ coeffHeight F < B^(19/25:ℝ) ∧ shortFree F (M*B))) :
    Claim.movingEightModel := by
  intro K _ _ n
  by_cases below : n < 8
  · intro ε _
    refine ⟨1,zero_lt_one,?_⟩
    rintro F _ _ _ ⟨rank,_⟩
    have := effective_le_variables F
    omega
  by_cases eight : n = 8
  · subst n
    have start : withEpsilon K 8 (fun _ _ ↦ True) := fun ε pos ↦
      cubicEstimate_of_variety (d:=6) (six K 7 ε pos)
    exact start.monoFamily fun _ _ _ _ ↦ trivial
  obtain ⟨a,rfl⟩ : ∃ a, n = 8+a := ⟨n-8,by omega⟩
  let P (G : Poly K 8) := effective G = 8 ∧ movingEight (geometric G)
  have start : withEpsilon K 9 (fun _ _ ↦ True) := fun ε pos ↦
    cubicEstimate_of_variety (d:=7) (seven K 8 ε pos)
  have lift := ind K 8 1 P (by decide) (start.monoFamily fun _ _ _ _ ↦ trivial)
  apply (lift ?_ a (by omega)).monoFamily
  · intro F _ _ model
    exact (movingEight_effectivePresentation F).mp model
  intro j hj
  let N := 8+j+1
  have lo : 10 ≤ N := by dsimp [N]; omega
  by_cases hi : N ≤ 11
  · obtain ⟨D,one,small⟩ := eightEffective_shortFree_lowerRange K N lo hi
    obtain ⟨M,hM,mid⟩ := count K N lo hi
    refine ⟨max D M,zero_lt_one.trans_le (one.trans (le_max_left ..)),?_⟩
    intro ε pos
    obtain ⟨C,hC,bound⟩ := (((strong K N).union small).union mid) ε pos
    refine ⟨C,hC,?_⟩
    rintro F geo B big ⟨present,free⟩
    apply bound F geo B big
    obtain ⟨rank,model⟩ := (movingEight_effectivePresentation F).mpr present
    by_cases high : B^(19/25:ℝ) ≤ coeffHeight F
    · exact Or.inl (Or.inl ⟨by omega, high⟩)
    by_cases low : coeffHeight F ≤ B^(((N-8:ℕ):ℝ)/5)
    · exact Or.inl (Or.inr ⟨rank,low,fun x hx ↦ free x ⟨hx.1,hx.2.1,
        fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right (le_max_left D M) (by linarith))⟩⟩)
    · exact Or.inr ⟨rank,model,lt_of_not_ge low,lt_of_not_ge high,fun x hx ↦ free x
        ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right (le_max_right D M) (by linarith))⟩⟩
  · obtain ⟨M,one,pts⟩ := eightEffective_largeAmbient_shortFree boxesAndGrid_proved K N (by omega)
    refine ⟨M,zero_lt_one.trans_le one,((strong K N).union pts).monoFamily ?_⟩
    rintro F B _ ⟨present,free⟩
    by_cases high : B^(19/25:ℝ) ≤ coeffHeight F
    · exact Or.inl ⟨by omega,high⟩
    exact Or.inr ⟨((movingEight_effectivePresentation F).mpr present).1, le_of_not_ge high,free⟩

end DimensionGrowth
