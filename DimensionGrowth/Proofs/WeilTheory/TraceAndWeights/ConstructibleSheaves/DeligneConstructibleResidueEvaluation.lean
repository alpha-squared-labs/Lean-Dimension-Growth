/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleResiduePoints

/-! Descended polynomial parameters recover the original values at every
rational tuple on the geometric fibre. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Deligne
open FourierConstructibleCurve
set_option quotPrecheck false
variable {k : Type} [Field k] {m n : ℕ} (A : Phase k m n) (t : Vec (Alg k) m)
local notation "Ω" => Alg k
local notation "F" => ↥(parameterResidueField t)
local notation "V" => vanishingIdeal Ω (A.domain t)
local notation "φ" => MvPolynomial.map (σ := Fin n) (algebraMap (parameterResidueField t) Ω)
variable {L : Type} [Field L] [Algebra (parameterResidueField t) L]

/-- Evaluating a descended class gives the original value over any
extension presenting the point. -/
theorem residuePrincipal_eval_value (j : L →ₐ[F] Ω) {v : Vec Ω n → Ω}
    (M : ConstructiblePhaseModel (k := k) (A.domain t) v) (p : Poly F n)
    (hp : Ideal.Quotient.mk (V) ((φ) p) = M.phase)
    (x : Vec L n) (hx : extendVec j.toRingHom x ∈ A.domain t) :
    j (aeval x p) = v (extendVec j.toRingHom x) := by
  let y := extendVec j.toRingHom x
  let z : zeroLocus Ω (V) := ⟨y,zeroLocus_vanishingIdeal_le _ hx⟩
  have hz := M.evaluation_eq z hx
  rw [← hp,evaluation_mk] at hz
  exact (residuePolynomial_eval t j x p).symm.trans hz

end DimensionGrowth.Deligne
