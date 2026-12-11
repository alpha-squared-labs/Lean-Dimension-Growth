/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.OutputSystems.SingleLineFiveEffectiveRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineShortFreeCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.OutputSystems.SingleLineFourCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SevenOutputs.SevenOutputNonoppositeRows
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryAllHeights
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! The five-output `Claim.singleLineSmallFibers` table counts the original boxes with a short-free
vertex. The coefficient cutoff and induction apply to the same geometric
family throughout, over the original number field. -/
public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth.SingleLineFive

theorem allHeights (seven : Claim.cubicSevenfolds) (cut : Claim.strongCoefficientCutoff)
    (ind : Claim.fixedFamilyInduction) (five : SingleLineEffectiveNonoppositeRows 5)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    withEpsilon K n (fun F _ ↦ singleLineSmallFibreModel 5 F) := by
  let cond (M : NormalForms (Alg K) 4 5) := singleLine M.base ∧ M.genericallyFinite ∧
    ∀ y≠0,affineDim (M.fiber y)≤1
  let P (G : Poly K 9) := effective G=9 ∧ geomNormal G 4 5 cond
  have eff {m} {F : Poly K m} (geo : geoForm 3 F) (shape : singleLineSmallFibreModel 5 F) :
      effective F=9 := by
    obtain ⟨Q,model,_,gen,_⟩ := shape
    exact genericallyFiniteNormal_effective geo.1 Q model gen
  by_cases enough : 9≤n
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le enough
    have start : withEpsilon K 9 (fun _ _ ↦ True) := fun ε ep ↦ cubicEstimate_of_variety (d:=7) (seven K 8 ε ep)
    apply (ind K 9 0 P (by decide) (start.monoFamily fun _ _ _ _ ↦ trivial) ?_ a (Nat.zero_le _)).monoFamily
    · exact fun F _ geo shape ↦ (geomNormal_effectivePresentation cond F).mp ⟨eff geo shape,shape⟩
    intro t _
    let m := 9+t+1
    obtain ⟨R,one,short⟩ := singleLine_shortFree_of_nonopposite 5 (by decide) five K m (by dsimp [m];omega) (by dsimp [m];omega)
    refine ⟨R,zero_lt_one.trans_le one,((cut K m).union short.withEpsilon).monoFamily ?_⟩
    rintro F B _ ⟨model,free⟩
    by_cases high : B^(19/25:ℝ)≤coeffHeight F
    · exact Or.inl ⟨by dsimp [m];omega,high⟩
    exact Or.inr ⟨((geomNormal_effectivePresentation cond F).mpr model).2,le_of_not_ge high,free⟩
  intro ε _
  refine ⟨1,one_pos,?_⟩
  intro F geo _ _ shape
  exact (enough ((eff geo shape).symm.le.trans (effective_le_variables F))).elim

theorem smallFibres (seven : Claim.cubicSevenfolds) (cut : Claim.strongCoefficientCutoff)
    (ind : Claim.fixedFamilyInduction) (five : SingleLineEffectiveNonoppositeRows 5)
    (six : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),sharp K n (fun F _ ↦ singleLineSmallFibreModel 6 F)) :
    Claim.singleLineSmallFibers := by
  intro K _ _ n
  have sixSeven : sharp K n (fun F _ ↦ withNormal F 4 (fun f M ↦ 6≤f ∧ f≤7 ∧ singleLine M.base ∧
      M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤1)) := by
    obtain ⟨c,cp,six⟩ := six K n
    obtain ⟨d,_,seven⟩ := sevenOutput_singleLine_sharp_proved K n
    refine ⟨max c d,lt_max_of_lt_left cp,?_⟩
    rintro F geo B hi ⟨f,M,model,lo,up,line,gen,small⟩
    rcases (show f=6 ∨ f=7 by omega) with rfl|rfl
    · exact (six F geo B hi ⟨M,model,line,gen,small⟩).weaken
        (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    · exact (seven F geo B hi ⟨M,model,line,gen,small⟩).weaken
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  refine ⟨?_,sixSeven⟩
  apply ((singleLineFourFinite_count seven K n).union
    ((allHeights seven cut ind five K n).union sixSeven.withEpsilon)).monoFamily
  rintro F _ _ ⟨f,M,model,lo,hi,line,gen,small⟩
  rcases (show f=4 ∨ f=5 ∨ 6≤f by omega) with rfl|rfl|six
  · exact Or.inl ⟨M,model,line,gen,small⟩
  · exact Or.inr (Or.inl ⟨M,model,line,gen,small⟩)
  · exact Or.inr (Or.inr ⟨f,M,model,six,hi,line,gen,small⟩)

end DimensionGrowth.SingleLineFive
