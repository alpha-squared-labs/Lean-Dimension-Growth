/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkCharacterField
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkIntegralDeterminant
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkMeromorphicContinuation
import Mathlib.Tactic

/-! Rationality of the actual toric trace exponential. The original
complex character fixes all of its algebraic power sums. The determinant
supplies meromorphic continuation at p, and the finite orbit matrices
supply integrality over a single cyclotomic number field. -/
@[expose] public noncomputable section
open PowerSeries NumberField
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

theorem DworkRationalSeries.map {E K : Type} [Field E] [Field K] {F : PowerSeries E}
    (h : DworkRationalSeries F) (v : E →+* K) : DworkRationalSeries (PowerSeries.map v F) := by
  obtain ⟨P,Q,q,e⟩ := h
  have pol (U : Polynomial E) : PowerSeries.map v (U : PowerSeries E)=(U.map v : Polynomial K) := by
    ext n; simp
  exact ⟨P.map v,Q.map v,Polynomial.map_ne_zero q,by rw [←pol,←map_mul,e,pol]⟩

set_option maxHeartbeats 800000 in
theorem dworkIntegerTorus_rational {k J E : Type} [Field k] [Fintype k] [Fintype J] [Field E] [NumberField E]
    (p : ℕ) [Fact p.Prime] (u : E →ₐ[ℚ] PadicComplex p) (χ : AddChar k (𝓞 E)) (f : MvPolynomial J k)
    (neg : Bool) :
    let S := fun n ↦ if neg then -((dworkExtensionSum χ f n : 𝓞 E):E) else ((dworkExtensionSum χ f n : 𝓞 E):E)
    DworkMeromorphicDiscs (dworkTraceL (fun n ↦ u (S n))) → DworkRationalSeries (dworkTraceL S) := by
  intro S mero
  let C := (Fintype.card k:ℝ)^Fintype.card J
  have large : 1≤C := one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α:=k))
  change DworkRationalSeries (dworkTraceL S)
  refine dworkRationalityCriterion p u (dworkTraceL S) ?_ large ?_ ?_
  · intro n
    let v := (IsAlgClosed.lift (R:=ℚ) (S:=E) (M:=ℂ)).toRingHom
    let w := v.comp (algebraMap (𝓞 E) E)
    obtain ⟨b,h⟩ := dworkExtension_signedL_coeff χ f w neg n
    have hb : (b:E)=coeff n (dworkTraceL S) := by
      apply v.injective
      rw [←coeff_map v,dworkTraceL_map]
      simpa only [S,w,RingHom.comp_apply,RingOfIntegers.coe_eq_algebraMap,apply_ite v,map_neg] using h
    exact hb ▸ b.property
  · intro v n
    change ‖v.toRingHom (coeff n (dworkTraceL S))‖≤C^n
    rw [←coeff_map v.toRingHom,dworkTraceL_map]
    apply dworkTraceL_complex_bound _ (zero_le_one.trans large)
    intro i
    let w := v.toRingHom.comp (algebraMap (𝓞 E) E)
    have bd := dworkExtensionSum_complex_bound (w.toMonoidHom.compAddChar χ) f i
    rw [←dworkExtensionSum_map] at bd
    cases neg <;> simpa [S,C,w] using bd
  · rw [dworkTraceL_map]; exact mero

theorem dworkOriginalTorus_rational {k J : Type} [Field k] [Fintype k] [Fintype J]
    (p : ℕ) [Fact p.Prime] (ψ : AddChar k ℂ) (nt : ψ≠1) (f : MvPolynomial J k)
    (v : AlgebraicClosure ℚ →+* ℂ) (u : AlgebraicClosure ℚ →+* PadicComplex p)
    (A : ℕ → AlgebraicClosure ℚ) (hv : ∀ n,v (A (n+1))=torusExtensionTrace ψ f none (n+1))
    (neg : Bool) (mero : DworkMeromorphicDiscs (dworkTraceL (fun n ↦ if neg then -u (A n) else u (A n)))) :
    DworkRationalSeries (dworkTraceL (fun n ↦ if neg then -A n else A n)) := by
  obtain ⟨E,nf,χ,original⟩ := dworkCharacter_integerModel ψ nt v
  letI := nf
  let w := (v.comp E.val.toRingHom).comp (algebraMap (𝓞 E) E)
  have character : w.toMonoidHom.compAddChar χ=ψ := AddChar.ext _ _ original
  let B (n : ℕ) : E := (dworkExtensionSum χ f n : 𝓞 E)
  have same (n : ℕ) : E.val (B (n+1))=A (n+1) := by
    apply v.injective
    change w (dworkExtensionSum χ f (n+1))=_
    rw [dworkExtensionSum_map,character,dworkExtensionSum_complex,hv]
  let T (n : ℕ) := if neg then -B n else B n
  let up := (u.comp E.val.toRingHom).toRatAlgHom
  have eqp : dworkTraceL (fun n ↦ up (T n))=dworkTraceL (fun n ↦ if neg then -u (A n) else u (A n)) := by
    apply (dworkTraceL_eq_iff ..).mpr
    intro n; cases neg <;> simp [up,T] <;> exact congrArg u (same n)
  have rat := dworkIntegerTorus_rational p up χ f neg (eqp ▸ mero)
  have mapped := rat.map E.val.toRingHom
  rw [dworkTraceL_map] at mapped
  apply Eq.mp _ mapped
  congr 1
  apply (dworkTraceL_eq_iff ..).mpr
  intro n
  cases neg <;> simp [B,←same]

end DimensionGrowth.BettiPhaseGraph
