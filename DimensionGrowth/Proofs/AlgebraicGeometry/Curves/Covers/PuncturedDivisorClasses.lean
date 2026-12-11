/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic

/-! Restriction away from a degree-one point identifies degree-zero Weil
divisor classes with the divisor class group of the punctured chart. -/

@[expose] public noncomputable section
open TauCeti.AlgebraicGeometry (WeilDivisor)

namespace DimensionGrowth.DivisorMoving
variable {X G : Type*} [AddCommGroup G]

/-- Omit a single point from the group of Weil divisors. -/
def restrictAway (o : X) : WeilDivisor X →+ WeilDivisor {x : X // x ≠ o} :=
  WeilDivisor.pullback Subtype.val_injective

/-- A divisor with zero restriction away from one point is supported at that point. -/
theorem eq_point_of_restrictAway_eq_zero (o : X) (d : WeilDivisor X)
    (h : restrictAway o d = 0) : d = d.coeff o • WeilDivisor.ofPoint o := by
  apply WeilDivisor.ext
  intro x
  by_cases hx : x = o
  · simp [hx]
  · have q := congrArg (fun t : WeilDivisor {x : X // x ≠ o} ↦ t.coeff ⟨x,hx⟩) h
    simpa [restrictAway,WeilDivisor.coeff_ofPoint_of_ne hx] using q

/-- A degree-zero divisor is uniquely determined by its coefficients away
from one degree-one point. The omitted coefficient is minus their sum. -/
def degreeZeroPuncture (o : X) :
    WeilDivisor.degreeZeroSubgroup X ≃+ WeilDivisor {x : X // x ≠ o} := by
  let r := (restrictAway o).comp (WeilDivisor.degreeZeroSubgroup X).subtype
  apply AddEquiv.ofBijective r
  constructor
  · apply (injective_iff_map_eq_zero r).mpr
    intro a ha
    apply Subtype.ext
    have eq := eq_point_of_restrictAway_eq_zero o a.val ha
    have coeff : a.val.coeff o = 0 := by
      have dd := congrArg WeilDivisor.degree eq
      simpa using dd.symm
    simpa [coeff] using eq
  · intro d
    let b := WeilDivisor.pushforward Subtype.val d
    have off : o ∉ Set.range (Subtype.val : {x : X // x ≠ o} → X) :=
      fun ⟨x,hx⟩ ↦ x.property hx
    refine ⟨⟨b - WeilDivisor.degree b • WeilDivisor.ofPoint o, by
      simp [WeilDivisor.mem_degreeZeroSubgroup]⟩, ?_⟩
    change WeilDivisor.pullback (f := (Subtype.val : {x : X // x ≠ o} → X)) Subtype.val_injective (b - _ • _) = _
    rw [map_sub,map_zsmul,WeilDivisor.pullback_ofPoint_of_notMem_range _ off,smul_zero,sub_zero]
    exact WeilDivisor.pullback_pushforward _ d

/-- Principal divisors viewed inside the degree-zero divisors. -/
def degreeZeroPrincipal (princ : G →+ WeilDivisor X) (hp : ∀ g, WeilDivisor.degree (princ g) = 0) :
    G →+ WeilDivisor.degreeZeroSubgroup X := princ.codRestrict _ hp

/-- Deleting one degree-one point identifies the degree-zero divisor classes
of the complete curve with the full class group of the remaining chart. -/
def degreeZeroPunctureClasses (o : X) (princ : G →+ WeilDivisor X)
    (hp : ∀ g, WeilDivisor.degree (princ g) = 0) :
    ((WeilDivisor.degreeZeroSubgroup X) ⧸ (degreeZeroPrincipal princ hp).range) ≃+
      (WeilDivisor {x : X // x ≠ o} ⧸ ((restrictAway o).comp princ).range) := by
  apply QuotientAddGroup.congr _ _ (degreeZeroPuncture o)
  rw [← AddMonoidHom.range_comp]
  congr 1

end DimensionGrowth.DivisorMoving
