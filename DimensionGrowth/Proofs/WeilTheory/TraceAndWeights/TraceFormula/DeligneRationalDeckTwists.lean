/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneDeckTwistCoordinates

/-! Rational equations for the fixed points of the translated Frobenius on
each original phase fibre over a finite extension. -/
@[expose] public noncomputable section
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    (j : E →ₐ[k] Alg k) {m n : ℕ} (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
    (g : k × Bool) (D : DeckTwistCoordinates j g)
local notation "t" => extendVec j.toRingHom z
local notation "rat" => {y : Vec E n // extendVec j.toRingHom y ∈ A.domain (t)}

def rationalDeckTwistPoints :=
  Σ y : rat, {v : E // v^Fintype.card k-v = geometricValue j (A.value (t) (extendVec j.toRingHom y.val))-D.offset} ×
    {w : E // D.scale*w^2 = geometricValue j (A.unit (t) (extendVec j.toRingHom y.val))}

@[no_expose] def rationalDeckTwistEquiv :
    rationalDeckTwistPoints j A z g D ≃ phaseTranslatedLifts j A desc z g := by
  apply Equiv.sigmaCongrRight
  intro y
  have hv := phaseFibre_values_descend j A desc z y.val y.property
  let x := extendVec j.toRingHom y.val
  let a := A.value (t) x
  let b := A.unit (t) x
  let φ := phaseFieldFrobenius j
  let L (u : Fibre k a) := φ u.val = u.val + algebraMap k (Alg k) g.1
  let Q (u : {w : Alg k // w^2 = b}) := φ u.val = if g.2 then -u.val else u.val
  refine Equiv.trans ?_ (Equiv.subtypeProdEquivProd (p := L) (q := Q)).symm
  apply Equiv.prodCongr
  · have ha := D.additiveEquiv j g (geometricValue j a)
    have h : j (geometricValue j a) = a := hv.1
    rw [h] at ha
    exact ha
  · have hb := D.squareEquiv j g (geometricValue j b)
    have h : j (geometricValue j b) = b := hv.2
    rw [h] at hb
    exact hb

theorem rationalDeckTwist_count :
    Nat.card (rationalDeckTwistPoints j A z g D) = Nat.card (phaseTranslatedLifts j A desc z g) :=
  Nat.card_congr (rationalDeckTwistEquiv j A desc z g D)

end DimensionGrowth.Deligne
