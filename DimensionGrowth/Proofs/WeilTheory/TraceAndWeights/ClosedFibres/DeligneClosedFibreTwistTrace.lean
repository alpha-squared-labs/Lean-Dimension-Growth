/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneAffineDeckTwistTrace
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePhaseDeckTrace
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

/-! Arithmetic compact trace of each translated fixed-point class on a
closed affine phase fibre with polynomial representatives over the given
extension. The quotient may be nonreduced. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    {m n : ℕ} (j : E →ₐ[k] Alg k) (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
local notation "t" => extendVec j.toRingHom z
local notation "rat" => {y : Vec E n // extendVec j.toRingHom y ∈ A.domain (t)}

variable (I : Ideal (Poly E n))
local notation "Ring₀" => Poly E n ⧸ I
local notation "π" => Ideal.Quotient.mkₐ E I

private def quotientCoordinates (x : (Ring₀) →ₐ[E] E) : Vec E n := fun i ↦ x ((π) (X i))

omit [Fintype E] in
private theorem quotientEvaluation (x : (Ring₀) →ₐ[E] E) (P : Poly E n) :
    x ((π) P) = eval (quotientCoordinates I x) P := by
  exact DFunLike.congr_fun (MvPolynomial.aeval_unique (x.comp (π))) P

private def quotientPoints :
    ((Ring₀) →ₐ[E] E) ≃ {y : Vec E n // ∀ P ∈ I, eval y P = 0} := by
  let f (x : (Ring₀) →ₐ[E] E) : {y : Vec E n // ∀ P ∈ I, eval y P = 0} :=
    ⟨quotientCoordinates I x,fun P h ↦ (quotientEvaluation I x P).symm.trans ((congrArg x (Ideal.Quotient.eq_zero_iff_mem.mpr h)).trans (map_zero x))⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y eq
    apply AlgHom.ext
    intro u
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective u
    exact (quotientEvaluation I x P).trans (((congrArg (fun v ↦ eval v P) (congrArg Subtype.val eq))).trans (quotientEvaluation I y P).symm)
  · intro y
    let x := Ideal.Quotient.liftₐ I (aeval (R := E) y.val) y.property
    refine ⟨x,Subtype.ext (funext fun i ↦ ?_)⟩
    change (aeval (R := E) y.val) (X i) = y.val i
    exact aeval_X .. 

/-- Both root coordinates are retained when the polynomial chart is identified
with the original translated fixed points. -/
def closedFibre_twistEquiv (P Q : Poly E n)
    (cut : ∀ y : Vec E n, extendVec j.toRingHom y ∈ A.domain (t) ↔ ∀ f ∈ I, eval y f = 0)
    (values : ∀ y : rat, j (eval y.val P) = A.value (t) (extendVec j.toRingHom y.val) ∧
      j (eval y.val Q) = A.unit (t) (extendVec j.toRingHom y.val))
    (g : k × Bool) (D : DeckTwistCoordinates j g) :
    (Σ x : (Ring₀) →ₐ[E] E, {v : E // v^Fintype.card k-v = x ((π) P)-D.offset} ×
      {w : E // D.scale*w^2 = x ((π) Q)}) ≃ phaseTranslatedLifts j A desc z g := by
  let base : ((Ring₀) →ₐ[E] E) ≃ rat :=
    (quotientPoints I).trans (Equiv.subtypeEquivRight fun y ↦ (cut y).symm)
  have val (x : (Ring₀) →ₐ[E] E) :
      x ((π) P) = geometricValue j (A.value (t) (extendVec j.toRingHom (base x).val)) ∧
      x ((π) Q) = geometricValue j (A.unit (t) (extendVec j.toRingHom (base x).val)) := by
    obtain ⟨h₁,h₂⟩ := values (base x)
    rw [← h₁,← h₂]
    have inv (u : E) : geometricValue j (j u) = u := Function.leftInverse_invFun j.injective u
    rw [inv,inv]
    exact ⟨quotientEvaluation I x P,quotientEvaluation I x Q⟩
  let eqv : (Σ x : (Ring₀) →ₐ[E] E, {v : E // v^Fintype.card k-v = x ((π) P)-D.offset} ×
      {w : E // D.scale*w^2 = x ((π) Q)}) ≃ rationalDeckTwistPoints j A z g D :=
    Equiv.sigmaCongr base (fun x ↦
      (Equiv.subtypeEquivRight fun _ ↦ by rw [(val x).1]).prodCongr
      (Equiv.subtypeEquivRight fun _ ↦ by rw [(val x).2]))
  exact eqv.trans (rationalDeckTwistEquiv j A desc z g D)

/-- Every translated Frobenius fixed set on the specified closed affine
fibre is counted by actual arithmetic compact characteristic roots in degrees
through twice its ambient dimension. -/
theorem closedFibre_translatedTrace (P Q : Poly E n)
    (cut : ∀ y : Vec E n, extendVec j.toRingHom y ∈ A.domain (t) ↔ ∀ f ∈ I, eval y f = 0)
    (values : ∀ y : rat, j (eval y.val P) = A.value (t) (extendVec j.toRingHom y.val) ∧
      j (eval y.val Q) = A.unit (t) (extendVec j.toRingHom y.val))
    (g : k × Bool) (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e)
    (hp : 2 ≠ p) (ι : ℚ_[2] →+* ℂ) :
    ∃ roots : ℕ → Multiset ℂ, (∀ i, ∀ α ∈ roots i, CompactWeightSource E ι i α) ∧
      (Nat.card (phaseTranslatedLifts j A desc z g) : ℂ) =
        ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i * (roots i).sum := by
  let D := deckTwistCoordinates j g
  rw [← Nat.card_congr (closedFibre_twistEquiv j A desc z I P Q cut values g D)]
  have dim : ringKrullDim (Ring₀) ≤ n := (ringKrullDim_quotient_le I).trans (by
    simp [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field])
  exact affineDeckTwist_trace j g D ((π) P) ((π) Q) n dim p e card hp ι

end DimensionGrowth.Deligne
