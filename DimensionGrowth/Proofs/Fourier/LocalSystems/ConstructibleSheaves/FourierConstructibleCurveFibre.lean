/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleCurveOpen
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTwistPhase
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistExceptionalLocus

/-! The open model of the actual geometric Fourier fibre and its phase
at the original frequency. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.Twists
open FourierConstructibleCurve
variable {k : Type} [Field k] {p n m b : ℕ} (T : Twists k p n m)
  (size : T.size b) (z : Vec (Alg k) p) (dim : affineDim (T.domain z) ≤ 1)
set_option quotPrecheck false
local notation "Ω" => Alg k
local notation "S" => T.domain z
local notation "cx" => (show ∃ d, complexity S d from ⟨b,T.baseFibre_complexity size z⟩)

/-- The original, possibly reducible geometric fibre, represented as an open subscheme. -/
abbrev curveOpen : (Spec (.of (Poly Ω n ⧸ vanishingIdeal Ω S))).Opens := domainOpen S cx dim

/-- Boundary finiteness in the whole ambient scheme, at the fixed parameter. -/
theorem curveOpen_cofinite : (Set.range (T.curveOpen size z dim).ι)ᶜ.Finite :=
  domainOpen_cofinite S cx dim

/-- The parameter and frequency are held fixed, with the source point varying
in the original fibre. The right side is the original Fourier phase. -/
theorem curveOpen_point_phase (w : Vec Ω m) (x : S) :
    point S cx dim x ≫ FourierConstructibleCurve.phase S cx dim (T.phasePolynomial z w) =
      Spec.map (CommRingCat.ofHom
        (Polynomial.aeval (R := Ω) (eval (Fin.append z x.val) (geometric T.phase) + dot w (T.D z x.val))).toRingHom) := by
  rw [point_phase,T.phasePolynomial_eval]

end DimensionGrowth.Twists
