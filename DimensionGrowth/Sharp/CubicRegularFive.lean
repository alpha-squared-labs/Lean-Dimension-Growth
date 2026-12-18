/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Sharp.ShortParents
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.ShortCubicSpaces
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimension
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.IndependentCubicSurfaces
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumSurfaceFlags
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import Mathlib.Tactic

/-! The paired surface flags of a normal cubic fivefold. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
open SharpSections

def Claim.cubicFiveFlags : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], regularMinimumExceptionCount K 0 0

theorem Result.cubicFiveFlags : Claim.cubicFiveFlags := by
  intro K _ _
  exact flags latticeMinima K 0 (parents K 4 le_rfl (Result.cubicFourfold K))
    (abnormalInitial_ambient_empty K 6 0)

def Claim.cubicRegularFive : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C > (0:ℝ), ∀ F : Poly K 7,
    geoForm 3 F → ¬singularCodim F 1 → 6 ≤ effective F → ∀ B ≥ (2:ℝ),
    CardBound (atHeight (hypersurface F) B) (C*B^5)

theorem Result.cubicRegularFive : Claim.cubicRegularFive := by
  intro K _ _
  obtain ⟨A,hA,hit⟩ := regularMinimum_originalCutoff latticeMinima K 0 _ _
    fivefoldFlag_indices.1 fivefoldFlag_indices.2 (by norm_num) fivefoldFlag_widths
  obtain ⟨c,hc,missed⟩ := Result.cubicFiveFlags K
  obtain ⟨g,hg,proper⟩ := Result.cubicShortIntegral K 7 (by decide) hA
  obtain ⟨u,hu,spaces⟩ := normalCubic_shortCodimThreePoints cubicSurfaces_proved K 3 hA
  refine ⟨c+g+u,by positivity,?_⟩
  intro F geo normal rank B hB
  obtain ⟨s,_,cod⟩ := cubic_singularCodim_exists geo
  have ne : s ≠ 1 := fun eq ↦ normal (eq ▸ cod)
  obtain ⟨v,dim,rel⟩ := cod
  have small : dimAtMost (singularCone (geometric F)) 4 := Or.inr ⟨v,dim,by omega⟩
  have unit : 1 ≤ B := by linarith
  let D := A*B^(1/2:ℝ)
  have hd : 1 ≤ D := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow unit (by norm_num))
  have cap : D ≤ A*B := mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_one_le unit (by norm_num)) (zero_le_one.trans hA)
  have rest := missed F B geo normal rank hB
  have sections := proper F B D geo normal (by omega) hB hd (by norm_num [D])
  have short := spaces F geo (by omega) small B unit
  rw [show (((0+6:ℕ):ℝ)+1)-2+0 = 5 by norm_num,Real.rpow_ofNat B 5] at rest
  rw [show ((7:ℕ):ℝ)-2 = 5 by norm_num,Real.rpow_ofNat B 5] at sections
  rw [add_mul,add_mul]
  apply ((rest.union sections).union short).subset
  intro p hp
  by_cases regular : hasRegularMinimumSections (s:=0) F p
  · rcases hit F p B geo.1 unit hp.2 regular with ⟨W,inside,hW,rk,van⟩ | integral
    · exact Or.inr ⟨⟨W,rk,hW.trans cap,baseSpace_vanishesOn W F van,inside⟩,hp.2⟩
    · exact Or.inl (Or.inr ⟨hp,integral⟩)
  · exact Or.inl (Or.inl ⟨hp,regular⟩)

end DimensionGrowth
