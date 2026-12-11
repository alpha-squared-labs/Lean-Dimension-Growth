/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusFractionArtinSchreier
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusArtinSchreierCoinvariants

/-! The Artin–Schreier twist by κρ has zero geometric coinvariants on
each of the two ratio curves, for every nonzero scalar κ and every
nontrivial character of the finite constant field. -/
public noncomputable section
open CategoryTheory CommAlgCat Polynomial
namespace DimensionGrowth

variable {K : Type} [Field K] [IsAlgClosed K] (U : K) (conic : Bool)
local notation "R" => LaurentPolynomial K
local notation "S" => ratioTorusSource U conic
local notation "ρ" => AdjoinRoot.root (X^2-(X-C (ratioTorusCoefficient U conic)))
variable [IsDomain (ratioTorusSource U conic)]
local notation "Ω" => AlgebraicClosure (FractionRing (S))

theorem ratioTorus_kappaRootCoinvariants_of_nonzeroConstant {k : Type} [Field k] [Fintype k]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] [Algebra k (LaurentPolynomial K)]
    (hU : U≠0) (odd : (2:K)≠0) (κ : K) (hκ : κ≠0)
    {C : Type*} [Field C] (ψ : AddChar k C) (nt : ψ≠1)
    {V : Type*} [AddCommGroup V] [Module C V]
    (M : Representation C (Aut (FiniteEtale.fiber.{0} (R) (Ω))) V) :
    Subsingleton (ratioTorus_affineTwistedPullback U conic (algebraMap (R) (S) (LaurentPolynomial.C κ)*(ρ)) ψ M).Coinvariants := by
  let _ : CharP K p := ratioTorus_constantField_charP (K:=K) k p
  have np : p≠2 := by
    rintro rfl
    exact odd (by simpa using CharP.cast_eq_zero K 2)
  have gt : 2<p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm np)
  exact ratioTorus_kappaRootCoinvariants U conic hU odd _ ψ nt
    (ratioTorusFraction_traceMultiples_noASRoot U conic gt hU κ hκ) M

end DimensionGrowth
