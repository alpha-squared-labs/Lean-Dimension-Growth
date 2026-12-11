/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryMixedKloosterman

/-! The only ordinary square-centre pullbacks needed for number fields
are an explicit three-parameter family of monic sextics. -/

@[expose] public noncomputable section
open Polynomial
open scoped Classical
namespace DimensionGrowth

def fixedSquareKlParameter {k : Type} [Field k] (m d e x : k) : k :=
  x*(x-1)*(m+d*x+e*x^2+x^3*(x-2))

def fixedSquareKlTwist {k : Type} [Field k] (m d e x : k) : k :=
  -m-d-e*x+3*x^2-2*x^3

/-- The same three frequencies occur in both polynomials. The
Kloosterman sum has its original normalization and is completed at zero. -/
def FixedSquareKloostermanBound : Prop :=
  ∃ (p : ℕ) (A : ℝ),∀ (k : Type) [Field k] [Fintype k], max 3 p<ringChar k →
    ∀ (m d e : k) (ψ : AddChar k ℂ),ψ≠1 →
      ‖∑ x : k,ψ (fixedSquareKlTwist m d e x)*kloostermanSum ψ 1 (fixedSquareKlParameter m d e x)‖≤A*residueSize k

private theorem fixedFormulas {k : Type} [Field k] (m d e x : k) :
    (squareCentreKloostermanParameter 0 1 1 1 m d e).eval x=fixedSquareKlParameter m d e x ∧
    (squareCentreKloostermanTwist 0 1 1 1 m d e).eval x=fixedSquareKlTwist m d e x := by
  constructor <;>
    simp only [squareCentreKloostermanParameter,squareCentreKloostermanTwist,squareCentreKlParameterValue,
      squareCentreKlTwistValue,fixedSquareKlParameter,fixedSquareKlTwist,eval_C,eval_X,eval_mul,eval_sub,
      eval_add,eval_pow,eval_neg,eval_ofNat] <;> ring

/-- A bound just for the fixed sextic family pays an additive 3q mask
error and supplies the fixed rational surface estimate. -/
theorem fiveTernary_fixedSurface_of_fixedKloosterman (bound : FixedSquareKloostermanBound) :
    UniformFixedSquareSurfaceBound := by
  obtain ⟨p,A,bound⟩ := bound
  refine ⟨p,A+3,?_⟩
  intro k _ _ large m d e ψ nt
  let S := ∑ x : k,ψ (fixedSquareKlTwist m d e x)*kloostermanSum ψ 1 (fixedSquareKlParameter m d e x)
  let V := ∑ y : k,∑ s : k,if squareCentreChartOpen 1 1 s y then ψ (squareCentrePhase 0 1 1 1 m d e s y) else 0
  have err : ‖V-S‖≤3*residueSize k := by
    simpa only [V,S,(fixedFormulas m d e _).1,(fixedFormulas m d e _).2] using
      fiveTernary_squareChart_klPullback 0 1 1 1 m d e one_ne_zero one_ne_zero ψ nt
  have small : ‖S‖≤A*residueSize k := bound k large m d e ψ nt
  have tri := norm_add_le (V-S) S
  rw [sub_add_cancel] at tri
  change ‖V‖≤_
  linarith

theorem fiveTernary_fixedKloosterman_of_mixedKloosterman (bound : MixedKloostermanBound) :
    FixedSquareKloostermanBound := by
  obtain ⟨p,A,bound⟩ := bound
  refine ⟨p,A,?_⟩
  intro k _ _ large m d e ψ nt
  have char : 3<ringChar k := lt_of_le_of_lt (le_max_left ..) large
  let : NeZero (2:k) := ⟨Ring.two_ne_zero (by omega)⟩
  let : NeZero (3:k) := ⟨fun z ↦ char.not_ge (Nat.le_of_dvd (by decide) ((ringChar.spec k 3).mp (by simpa using z)))⟩
  have deg := fiveTernary_klPullback_degrees 0 1 1 1 m d e one_ne_zero one_ne_zero
  have six : (squareCentreKloostermanParameter 0 1 1 1 m d e).natDegree=6 := by simpa using deg.1
  have h := bound k large ψ nt _ _ (Or.inr six)
    (fiveTernary_klPullback_derivative 0 1 1 1 m d e one_ne_zero one_ne_zero) deg.2.2
  simpa only [(fixedFormulas m d e _).1,(fixedFormulas m d e _).2] using h

end DimensionGrowth
