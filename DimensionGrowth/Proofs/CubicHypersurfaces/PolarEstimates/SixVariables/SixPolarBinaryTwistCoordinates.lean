/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryOriginalCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryParameters

/-! The twelve singular-family parameters and the eight polynomial
twists form a linear reordering of the original twenty coordinates. -/

public noncomputable section
open Matrix Module
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k]

theorem twist_parameterCoordinates (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3))) :
    ∃ L : Vec k (10+10) →ₗ[k] Vec k (12+8),Function.Surjective L ∧ ∀ s : Vec k (10+10),
      let x := e (front s)
      let v := normalCovector e (back s)
      let y := tangentCovector e (back s)
      L s=Fin.append (joinedBase (back (m:=2) x.2) v (front (m:=2) x.2) (front (m:=2) y))
        (Fin.append x.1 (back (m:=2) y)) := by
  obtain ⟨A,sur,read⟩ := opposite_parameterCoordinates e
  let perm : Fin 20 → Fin 20 := ![0,1,2,5,6,7,8,9,3,4,10,11,12,13,14,15,16,17,18,19]
  let rearrange := LinearMap.funLeft k k perm
  have inj : Function.Injective perm := by decide
  refine ⟨rearrange.comp A,(LinearMap.funLeft_surjective_of_injective k k perm inj).comp sur,?_⟩
  intro s
  change rearrange (A s)=_
  rw [read]
  funext i
  fin_cases i <;> rfl

end DimensionGrowth.SixPolarBinaryModel
