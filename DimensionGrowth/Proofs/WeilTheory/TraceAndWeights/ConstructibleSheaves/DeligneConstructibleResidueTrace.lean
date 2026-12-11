/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePolynomialTrace
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleResidueEvaluation

/-! All-extension trace formula for a principal fibre defined over its
parameter field, using only the power of the original residual spectrum. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    {m n : ℕ} (j : E →ₐ[k] Alg k) (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
local notation "Ω" => Alg k
local notation "t" => extendVec j.toRingHom z
local notation "L" => ↥(parameterResidueField (t))
local notation "V" => vanishingIdeal Ω (A.domain (t))
local notation "I" => residueClosureIdeal A (t)
local notation "φ" => MvPolynomial.map (σ := Fin n) (algebraMap (L) Ω)

include desc in
/-- The geometric parameter determines the exponent of every extension's
trace even if that extension is not the minimal field of its coordinates. -/
theorem residuePrincipal_tracePowers
    (M : ConstructiblePhaseModel (k := k) (A.domain (t)) (A.value (t)))
    (U : ConstructiblePhaseModel (k := k) (A.domain (t)) (A.unit (t)))
    (g P Q : Poly (L) n)
    (cut : ∀ y : zeroLocus Ω (V), y.val ∈ A.domain (t) ↔ eval y.val ((φ) g) ≠ 0)
    (hP : Ideal.Quotient.mk (V) ((φ) P) = M.phase) (hQ : Ideal.Quotient.mk (V) ((φ) Q) = U.phase)
    [Nontrivial (Localization.Away (Ideal.Quotient.mk (I) g))] (unit : IsUnit (principalPolynomialClass (I) g Q))
    (p a : ℕ) [Fact p.Prime] [CharP (L) p] (q : Fintype.card (L) = p^a) (hp : 2 ≠ p) [NeZero (2 : L)]
    {b : ℕ} (bound : A.bounded b) (ι : ℚ_[2] →+* ℂ) (ψ : AddChar k ℂ) :
    extensionSum A j ψ z = ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i *
      (((principalPolynomialOperators (I) g P Q unit k p a q hp ι).signedSpectrum ψ i).map
        (·^(parameterExtensionDegree j z))).sum := by
  let := (parameterFieldEmbedding j z).toRingHom.toAlgebra
  have : IsScalarTower k (L) E := IsScalarTower.of_algebraMap_eq' (parameterFieldEmbedding j z).comp_algebraMap.symm
  let := j.toRingHom.toAlgebra
  have : IsScalarTower (L) E Ω := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext fun x ↦ (parameterFieldEmbedding_commutes j z x).symm)
  have : IsScalarTower k E Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x ↦ (j.commutes x).symm)
  have : IsAlgClosure (L) Ω := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := k) (A := Ω) (L)⟩
  have : IsAlgClosure E Ω := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := k) (A := Ω) E⟩
  have ch : ringChar E = p := (Algebra.ringChar_eq (L) E).symm.trans (ringChar.eq (L) p)
  have : CharP E p := by rw [← ch]; exact ringChar.charP E
  have : NeZero (2:E) := ⟨Ring.two_ne_zero ((ringChar.eq E p) ▸ hp.symm)⟩
  let θ : E →ₐ[L] Ω := { j.toRingHom with commutes' := parameterFieldEmbedding_commutes j z }
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (parameterExtensionDegree_pos j z).ne'
  have q' : Fintype.card E = p^(a*(d+1)) := (parameterResidue_card_pow j z).symm.trans (by
    rw [q,hd,Nat.pow_mul])
  have pts := residuePrincipalPointTest A (t) desc g cut θ
  have vals (x hx) := And.intro (residuePrincipal_eval_value A (t) θ M P hP x hx)
    (residuePrincipal_eval_value A (t) θ U Q hQ x hx)
  rw [hd]
  exact principalPolynomial_trace_signedPowers (I) g P Q unit (IsAlgClosure.equiv (L) (Alg (L)) Ω)
    (IsAlgClosure.equiv E (Alg E) Ω) j A desc z p a q d q' hp ι bound pts vals ψ

end DimensionGrowth.Deligne
