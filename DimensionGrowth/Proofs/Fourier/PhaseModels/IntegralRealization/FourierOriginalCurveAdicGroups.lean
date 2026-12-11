/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalCurveFibre
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierOpenCurveAdic
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleCompactification

/-! The complex character specialization of the actual Fourier curve in its
coordinate compactification. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth
open ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem FourierFibreTopGroups.specialize {k R : Type} [Field k] [Fintype k] [CommRing R] [Nontrivial R]
    [Algebra k R] {r : R} {V Y : Scheme.{0}} {w : V ⟶ Spec (.of R)} [IsOpenImmersion w]
    {j : V ⟶ Y} [IsOpenImmersion j] {J : Type} [Finite J] (groups : FourierFibreTopGroups (k := k) r w j J)
    (large : 2^Nat.card J < ringChar k) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (d : ℕ) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit (fourierOpenAdicDiagram (k := k) r w j (d+2)))) :=
  fourierOpenAdic_specialize r w j groups.2.1 groups.2.2 large ι ψ nt d

/-- The specified geometric fibre, its Fourier phase at the original frequency,
and the coefficient maps induced by reduction at every binary precision. -/
def Twists.curveAdicCohomology {k : Type} [Field k] [Fintype k] {p n m b : ℕ}
    (T : Twists k p n m) (size : T.size b) (z : Vec (Alg k) p) (w : Vec (Alg k) m)
    (dim : affineDim (T.domain z) = 1) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) : ModuleCat.{0} Coeff :=
  let S := T.domain z
  letI := fourierCurve_ringNontrivial S dim
  let I := vanishingIdeal (Alg k) S
  let W := T.curveOpen size z dim.le
  let M := fourierConstructibleCompactification I W
  let r := Ideal.Quotient.mk I (T.phasePolynomial z w)
  (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit (fourierOpenAdicDiagram (k := k) r W.ι M.j i))

end DimensionGrowth
