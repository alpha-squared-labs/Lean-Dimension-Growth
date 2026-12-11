/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteLargeClasses
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteFibreGeometry
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.FiniteNormalSectionHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.OutputSystems.SingleLineFourMiddle

/-! The twelve-coordinate middle interval for a generically finite
five-output quaternary system, in the original relative height. -/
public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

/-- Effective rank nine and an on-cubic rank-eight Hessian witness suffice
for the twelve-coordinate, singular-codimension-three middle interval. -/
theorem fiveSingleLineFinite_twelve_of_hessianWitness (K : Type) [Field K] [NumberField K]
    (P : Poly K 12 → Prop) (full : ∀ {F}, geoForm 3 F → P F → effective F = 9)
    (witness : ∀ {F}, geoForm 3 F → P F →
      ∃ x : Vec (Alg K) 12, eval x (geometric F) = 0 ∧ 8 ≤ (hessian (geometric F) x).rank) :
    fiveSingleLineMiddleCount K 12 P 4 := by
  apply fiveSingleLineFinite_twelve_of_remainingBoxes K P full
  intro D unit
  refine ⟨1,le_rfl,?_⟩
  intro ε ep
  obtain ⟨C,cp,estimate⟩ := fiveSingleLineFinite_smallSpaceBox K 12 (by decide) D ε unit ep
  refine ⟨C,cp,?_⟩
  intro F S B geo cod model two coeff free dim singular height
  have one : 1 ≤ B := by linarith
  have normal : ¬singularCodim F 1 := by
    obtain ⟨i,di,hi⟩ := cod
    rintro ⟨j,dj,hj⟩
    have eq : i = j := by exact_mod_cast di.symm.trans dj
    omega
  have bound := estimate F S B geo normal two
    (coeff.trans ((Real.rpow_le_rpow_of_exponent_le one (by norm_num : (19/25:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)))
    (by simpa using free) dim singular (height.trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le one (by norm_num : (23/25:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
      (zero_le_one.trans unit))) (witness geo model) (fun p hp hess ↦
        fiveSingleLineFinite_largeFibreGeometry geo.1 (full geo model) S dim singular (zeroBox F B)
          (fun _ h ↦ h.2) p hp hess)
  norm_num at bound
  exact bound.subset (fun _ h ↦ h.1)

theorem fiveSingleLineFinite_twelve_proved (K : Type) [Field K] [NumberField K] :
    fiveSingleLineMiddleCount K 12 fiveSingleLineFiniteLevels 4 := by
  apply fiveSingleLineFinite_twelve_of_hessianWitness
  · rintro F geo ⟨M,form,_,finite,_⟩
    exact genericallyFiniteNormal_effective geo.1 M form finite
  · rintro F geo ⟨M,form,_,finite,_⟩
    exact M.genericallyFinite_sectionHessian (geo.1.map _) form finite 0

end DimensionGrowth
