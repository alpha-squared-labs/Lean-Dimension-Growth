/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioPhaseStalkComparison
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusArtinSchreierCoinvariants
import all DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusArtinSchreierCoinvariants

/-! The scalar factor on the two original charts of the count with a plane in the base, with the
minus sign in the phase of ratioPullback. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry CommAlgCat Polynomial TensorProduct
namespace DimensionGrowth
open ArtinSchreierTwist
set_option quotPrecheck false
variable {K : Type} [Field K] (U κ : K) (c : Bool)
local notation "R₀" => LaurentPolynomial K
local notation "S" => ratioTorusSource U c
variable [IsDomain (ratioTorusSource U c)]
local notation "E" => FractionRing (S)
local notation "Ωr" => AlgebraicClosure (E)
local notation "ρ" => AdjoinRoot.root (X ^ 2 - (X - Polynomial.C (ratioTorusCoefficient U c)))
local notation "r" => algebraMap (R₀) (S) (LaurentPolynomial.C (-κ)) * (ρ)
local notation "f" => algebraMap (S) (E)
local notation "Φ" => AffineEtaleStalk.geometricPoint (Ω := Ωr) (f)
variable {k : Type} [Field k] [Fintype k] [Algebra k (LaurentPolynomial K)]
  {C : Type} [Field C] (ψ : AddChar k C)
local notation "F" => characterSheaf (r) (finiteEtale_fibre k (S) (r)).1 ψ
local notation "χ" => affinePhaseCharacter k (Ωr) (r) (affinePhaseLift k (Ωr) (r)) ψ
local notation "post" => finiteEtale_fiberPostcomp (S) (Ωr)
local notation "base" => finiteEtale_fiberMap (R₀) (S) (Ωr)

/-- On either ratio chart, on the actual geometric generic stalk, the scalar
in the twist is exactly the stalk action of the sheaf with phase −κρ. -/
theorem ratioTorus_originalPhase_stalkAction (g : (Ωr) ≃ₐ[E] (Ωr))
    (v : ((Φ).sheafFiber (A := ModuleCat C)).obj (F)) :
    (AffineEtaleStalk.pointMap (f) g).sheafFiber.app (F) v =
      ((χ) (post (g.restrictScalars (S))) : C) • v :=
  ratioPhaseCharacter_stalkAction (r) ψ (affinePhaseLift k (Ωr) (r)) g v

open scoped TensorProduct
/-- Tensoring the genuine phase stalk with the torus representation realizes
the generic Galois action used in the coinvariant calculation. -/
theorem ratioTorus_originalPhase_tmul {V : Type*} [AddCommGroup V] [Module C V]
    (M : Representation C (Aut (FiniteEtale.fiber.{0} (R₀) (Ωr))) V)
    (g : (Ωr) ≃ₐ[E] (Ωr)) (v : ((Φ).sheafFiber (A := ModuleCat C)).obj (F)) (w : V) :
    ((AffineEtaleStalk.pointMap (f) g).sheafFiber.app (F) v) ⊗ₜ[C]
      (M (base (post (g.restrictScalars (S)))) w) =
    v ⊗ₜ[C] (ratioTorus_affineTwistedPullback U c (r) ψ M (post (g.restrictScalars (S))) w) := by
  rw [ratioTorus_originalPhase_stalkAction]
  exact TensorProduct.smul_tmul (R := C) ((χ) (post (g.restrictScalars (S))) : C) v
    (M (base (post (g.restrictScalars (S)))) w)

end DimensionGrowth
