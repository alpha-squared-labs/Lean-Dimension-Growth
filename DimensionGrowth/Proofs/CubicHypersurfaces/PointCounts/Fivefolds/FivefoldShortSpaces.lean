/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.ShortCubicSpaces
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.MainTheorem
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines

/-! The complement supplied by SEC and the short contained three-spaces
are counted at a common cutoff on the original fivefold. Normality and
effective rank are imposed only after the two separate reductions. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem fivefold_regularShortSpaces (flags : Claim.shortFlags) (surfaces : Claim.cubicSurfaces)
    (K : Type) [Field K] [NumberField K] :
    withEpsilon K 7 (fun F _ ↦ ¬singularCodim F 1 ∧ 6 ≤ effective F) := by
  intro η hη
  obtain ⟨A,c,hA,hc,others⟩ := shortFlags_outsideContained flags K (n := 7) (Or.inl rfl) hη (by intro impossible; contradiction)
  obtain ⟨u,hu,spaces⟩ := normalCubic_shortCodimThreePoints surfaces K 3 hA
  refine ⟨c+u,by positivity,?_⟩
  intro F geo B hB branch
  obtain ⟨normal,rank⟩ := branch
  obtain ⟨s,_,cod⟩ := cubic_singularCodim_exists geo
  have ne : s ≠ 1 := fun eq ↦ normal (eq ▸ cod)
  obtain ⟨v,dim,rel⟩ := cod
  have small : dimAtMost (singularCone (geometric F)) 4 := Or.inr ⟨v,dim,by omega⟩
  have unit : 1 ≤ B := by linarith
  let D := A*B^(((7:ℝ)-4)/(7-1))
  have cap : D ≤ A*B := mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le unit (by norm_num : ((7:ℝ)-4)/(7-1) ≤ 1)).trans_eq (Real.rpow_one B))
    (zero_le_one.trans hA)
  have rest := others F B geo normal rank hB
  have short := (spaces F geo (by omega) small B unit).weaken
    (show u*B^(3+2:ℕ) ≤ u*B^(((7:ℕ):ℝ)-2+η) by
      rw [← Real.rpow_natCast]; gcongr; norm_num; linarith)
  rw [add_mul]
  apply (rest.union short).subset
  intro p hp
  by_cases hit : shortContainedSpace F p.rep D
  · obtain ⟨W,inside,hW,rk,van⟩ := hit
    exact Or.inr ⟨⟨W,rk,hW.trans cap,baseSpace_vanishesOn W F van,inside⟩,hp.2⟩
  · exact Or.inl ⟨hp,hit⟩

theorem cubicFivefolds_of_shortFlags (flags : Claim.shortFlags) (surfaces : Claim.cubicSurfaces)
    (nonnormal : Claim.nonnormalOrPlaneCubicBase) (smallBase : Claim.surfaceBase) (cones : Claim.threefoldBase)
    (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection) : Claim.cubicFivefolds := by
  intro K _ _ N ε hε
  have all : withEpsilon K 7 (fun _ _ ↦ True) := by
    apply ((nonnormal K 7).union ((smallBase K 7).union ((cones K 7).union (fivefold_regularShortSpaces flags surfaces K)))).monoFamily
    intro F _ _ _
    by_cases bad : singularCodim F 1
    · exact Or.inl ⟨by decide,Or.inl bad⟩
    by_cases small : effective F ≤ 4
    · exact Or.inr (Or.inl ⟨by decide,small⟩)
    by_cases low : effective F ≤ 5
    · exact Or.inr (Or.inr (Or.inl ⟨by decide,low⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨bad,by omega⟩))
  obtain ⟨c,hc,hyper⟩ := all ε hε
  obtain ⟨C,hC,estimate⟩ := projectiveBound_of_projection proj desc K N 5 3 (by decide) ε hε
    ⟨c,hc,fun F geo B hB ↦ by simpa only [Nat.cast_ofNat,show (7:ℝ)-2 = 5 by norm_num] using hyper F geo B hB trivial⟩
  exact ⟨C,hC,fun I _ hp hd eq ↦ eq ▸ estimate I hp (eq ▸ hd)⟩

end DimensionGrowth
